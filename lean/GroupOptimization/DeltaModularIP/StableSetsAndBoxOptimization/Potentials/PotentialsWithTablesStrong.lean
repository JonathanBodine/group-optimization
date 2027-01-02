import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NearSignedBlocksHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Potentials.PotentialsWithTablesStrong.Default

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

namespace potentialsWithTables_aux_data

open Finset

section Driver

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program
open private by_parts from GroupOptimization.Minimization.Control

private theorem potentialsWithTablesStrong_aux_split {Ω : Type} {E : Env Ω}
    {C : Ω → Prop} [DecidablePred C] {P : Ω → Value → Prop}
    (test : Act E (fun i ↦ .bit (decide (C i))))
    (yes : ProgramBounds.ComputesProgram (E.on C) (fun i ↦ P i.val))
    (no : ProgramBounds.ComputesProgram (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) :
    ProgramBounds.ComputesProgram E P := by
  obtain ⟨p,a,ha,ht,hw⟩ := test
  obtain ⟨q,b,y,hb,bc,bt,bw,byes⟩ := yes
  obtain ⟨r,c,z,hc,cc,ct,cw,cno⟩ := no
  let d := fun u ↦ if t : C u then b ⟨u,t⟩ else c ⟨u,t⟩
  let out := fun u ↦ if t : C u then y ⟨u,t⟩ else z ⟨u,t⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := funext fun u ↦ by simp [d,u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := funext fun u ↦ by simp [d,u.2]
  have td : Time E.N (fun u ↦ (d u).time) := by
    apply by_parts (C := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have wd : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply by_parts (C := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨.branch (.code p) q r,fun u ↦ (a u).join (d u),out,?_,?_,
    (ht.add td).add (.const 1),hw.max wd,?_⟩
  · intro u
    have h := ha u
    by_cases hu : C u
    · simp only [decide_eq_true hu] at h
      simp only [d,out,dite_eq_left hu]
      exact .branchT (.code h) (hb ⟨u,hu⟩)
    simp only [decide_eq_false hu] at h
    simp only [d,out,dite_eq_right hu]
    exact .branchF (.code h) (hc ⟨u,hu⟩)
  · intro u
    simp only [Cost.join,(Seed.Integral.noCalls (ha u)).1,zero_add,d]
    split
    · exact bc ⟨u,by assumption⟩
    · exact cc ⟨u,by assumption⟩
  intro u
  dsimp only [out]
  split
  · exact byes ⟨u,by assumption⟩
  · exact cno ⟨u,by assumption⟩

private structure potentialsWithTablesStrong_aux_problem (q : ℕ) where
  n : ℕ
  m : ℕ
  t : ℕ
  P : Potentials n m t
  bounded : P.Bounded
  packed : ComponentPacking (linkGraph P.bounds.A P.y) q
  tables : ∀ j, OptionTable (P.C j)

private def potentialsWithTablesStrong_aux_size {q : ℕ}
    (i : potentialsWithTablesStrong_aux_problem q) :=
  i.n + i.m + i.t + ∑ j, (i.P.C j).size

/-- Each lower bound occupies a flag and one word. An absent bound has
the same word count with a bit or a rational as its second field. -/
private theorem potentialsWithTablesStrong_aux_readingWords (R : Readings n m) :
    R.input.words = (m * (n + n + 1) + m + 1) +
      ((m + m + 1) + (m * (1 + 1 + 1) + m + 1) + 1) + 1 ∧
    R.systemInput.words = (m * (n + n + 1) + m + 1) +
      ((m + m + 1) + (m * (1 + 1 + 1) + m + 1) + 1) + 1 := by
  have lower (f : Fin m → ℕ) (h : ∀ i, f i = 1 + 1 + 1) :
      ∑ i, f i = m * (1 + 1 + 1) := by simp [h]
  simp only [Readings.input,Readings.systemInput,Value.integerMatrix,Value.integerVector,
    Value.words,Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,true_and]
  rw [lower]
  intro i
  cases R.lower i <;> rfl

private theorem potentialsWithTablesStrong_aux_words (q : ℕ) :
    Time (potentialsWithTablesStrong_aux_size (q := q)) (fun i ↦ (start i.P.systemInput).words) := by
  let N := potentialsWithTablesStrong_aux_size (q := q)
  have n : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N potentialsWithTablesStrong_aux_size; omega
  have m : Time N (fun i ↦ i.m) := Small.base.mono fun i ↦ by unfold N potentialsWithTablesStrong_aux_size; omega
  have t : Time N (fun i ↦ i.t) := Small.base.mono fun i ↦ by unfold N potentialsWithTablesStrong_aux_size; omega
  have total : Time N (fun i ↦ ∑ j, (i.P.C j).size) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((m.mul row).add m).add (.const 1)
  have upper := (m.add m).add (.const 1)
  have lower := ((m.mul (.const (1+1+1))).add m).add (.const 1)
  have bounds := (mat.add ((upper.add lower).add (.const 1))).add (.const 1)
  have cost := (row.add row).add (.const 1)
  have fields : Time N (fun i ↦ ∑ j, (Value.pair (placementInput (i.P.y j))
      (potentialsWithTablesStrong_aux_entries (i.P.C j))).words) := by
    let r := fun i : potentialsWithTablesStrong_aux_problem q ↦ i.t
    have site : Time (fun i : Steps r ↦ N i.1) (fun i ↦ (placementInput (i.1.P.y i.2)).words) :=
      (((((Small.const 3).mul (n.add (.const 5))).add (.const 3)).add (.const 1)).pull
        Sigma.fst).mono fun _ ↦ potentialsWithTablesStrong_aux_placement _
    have count : Time (fun i : Steps r ↦ N i.1) (fun i ↦ (i.1.P.C i.2).size) :=
      (total.pull Sigma.fst).mono fun i ↦ single_le_sum (f := fun j ↦ (i.1.P.C j).size)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i.2)
    have entries := ((count.mul (.const (3+3+1+1+1))).add count).add (.const 1)
    refine Small.sum ?_ t
    simp only [potentialsWithTablesStrong_aux_entries,Value.words,Value.integerVector,
      Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (site.add entries).add (.const 1)
  have array := (fields.add t).add (.const 1)
  have input := (bounds.add ((cost.add array).add (.const 1))).add (.const 1)
  simp only [start,Potentials.systemInput,Value.words,potentialsWithTablesStrong_aux_readingWords,
    Value.fractions,Value.integerVector,Value.rats_words]
  exact ((Small.const (1+1+1+1)).add input).add (.const 1)

private def potentialsWithTablesStrong_aux_post (P : Potentials n m t) (b g ν : ℕ)
    (out : Value) : Prop :=
  ∃ xs, out = .ofList P.output xs ∧ (∀ z ∈ xs, P.Feasible z) ∧
    ∃ D, potentialsWithTables_aux_default P D ∧
      ∀ z, P.Feasible z → (potentialsWithTables_aux_exceptions P D z).card ≤ b →
        potentialsWithTables_aux_branch P g ν xs z

section Exceptions

/-- A branch is an array of indices. Zero denotes a free table and
index k+1 fixes position k. Repeated writes to a coordinate cause no harm. -/
private def potentialsWithTablesStrong_aux_slots (s : Fin t → ℕ) :
    List ((j : Fin t) × Fin (s j)) :=
  (List.ofFn fun j ↦ (List.finRange (s j)).map (Sigma.mk j)).flatten

private def potentialsWithTablesStrong_aux_write {s : Fin t → ℕ}
    (p : (Fin t → ℕ) × ((j : Fin t) × Fin (s j))) (i : Fin t) : ℕ :=
  if i = p.2.1 then p.2.2.val + 1 else p.1 i

private def potentialsWithTablesStrong_aux_branches (s : Fin t → ℕ) :
    ℕ → List (Fin t → ℕ)
  | 0 => [0]
  | b+1 =>
    let prev := potentialsWithTablesStrong_aux_branches s b
    prev ++ (prev ×ˢ potentialsWithTablesStrong_aux_slots s).map potentialsWithTablesStrong_aux_write

private theorem potentialsWithTablesStrong_aux_legal {s : Fin t → ℕ} {b : ℕ} {a : Fin t → ℕ}
    (h : a ∈ potentialsWithTablesStrong_aux_branches s b) : ∀ i, a i ≤ s i := by
  induction b generalizing a with
  | zero =>
    simp only [potentialsWithTablesStrong_aux_branches,List.mem_singleton] at h
    simp [h]
  | succ b ih =>
    rw [potentialsWithTablesStrong_aux_branches] at h
    rcases List.mem_append.mp h with old|new
    · exact ih old
    obtain ⟨⟨v,⟨j,k⟩⟩,mem,rfl⟩ := List.mem_map.mp new
    intro i
    change (if i = j then k.val + 1 else v i) ≤ s i
    split
    · subst i; exact k.isLt
    exact ih (List.mem_product.mp mem).1 i

private theorem potentialsWithTablesStrong_aux_cover (s : Fin t → ℕ) (b : ℕ)
    (z : ∀ j, Fin (s j)) (S : Finset (Fin t)) (small : S.card ≤ b) :
    ∃ a ∈ potentialsWithTablesStrong_aux_branches s b,
      (∀ i ∈ S, a i = (z i).val + 1) ∧ ∀ i ∉ S, a i = 0 := by
  induction b generalizing S with
  | zero =>
    have empty : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
    exact ⟨0,by simp [potentialsWithTablesStrong_aux_branches],by simp [empty]⟩
  | succ b ih =>
    rw [potentialsWithTablesStrong_aux_branches]
    rcases S.eq_empty_or_nonempty with empty|⟨j,hj⟩
    · obtain ⟨a,ha,hit⟩ := ih S (by simp [empty])
      exact ⟨a,List.mem_append_left _ ha,hit⟩
    obtain ⟨a,ha,hit,zero⟩ := ih (S.erase j) (by rw [card_erase_of_mem hj]; omega)
    have entry : (⟨j,z j⟩ : (j : Fin t) × Fin (s j)) ∈ potentialsWithTablesStrong_aux_slots s :=
      List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_map.mpr ⟨z j,by simp,rfl⟩⟩
    refine ⟨_,List.mem_append_right _ (List.mem_map.mpr
      ⟨(a,⟨j,z j⟩),List.mem_product.mpr ⟨ha,entry⟩,rfl⟩),?_⟩
    constructor
    · intro i hi
      change (if i = j then (z j).val + 1 else a i) = _
      split
      · subst i; rfl
      next ne => exact hit i (mem_erase.mpr ⟨ne,hi⟩)
    intro i hi
    have ne : i ≠ j := fun eq ↦ hi (eq.symm ▸ hj)
    change (if i = j then (z j).val + 1 else a i) = 0
    simpa only [ne,↓reduceIte] using zero i (fun h ↦ hi (mem_erase.mp h).2)

private def potentialsWithTablesStrong_aux_slotCode {s : Fin t → ℕ}
    (a : (j : Fin t) × Fin (s j)) : Value := .pair (.idx a.1.val) (.idx a.2.val)

private theorem potentialsWithTablesStrong_aux_slots_code {Ω : Type} {E : Env Ω}
    {t : Ω → ℕ} {s : ∀ i, Fin (t i) → ℕ} (lengths : SP E fun i ↦ .indices (s i)) :
    SP E fun i ↦ .list potentialsWithTablesStrong_aux_slotCode
      (potentialsWithTablesStrong_aux_slots (s i)) := by
  let L := fun i ↦ List.ofFn fun j ↦ (List.finRange (s i j)).map (Sigma.mk j)
  apply stableSetsWithPackingCertificate_aux_data.stableSetsWithPackingCertificate_aux_flatten (X := L)
  have raw : SP E (fun i ↦ .vec (t i) fun j ↦ .list potentialsWithTablesStrong_aux_slotCode
      ((List.finRange (s i j)).map (Sigma.mk j))) := by
    refine lengths.len.vec fun D l j ↦ ?_
    have len := (lengths.pull l).get (i := Sigma.snd) j
    refine len.finRange.listMap (f := fun i : Steps t ↦ Sigma.mk (β := fun k ↦ Fin (s i.1 k)) i.2)
      (d := fun _ ↦ potentialsWithTablesStrong_aux_slotCode) fun F k a ↦ ?_
    exact (j.pull k).both a
  refine raw.congr fun i ↦ Value.vec_eq (by simp [L]) fun j k eq ↦ ?_
  simp only [L,List.get_eq_getElem,List.getElem_ofFn]
  have e : j = (⟨k.val,by omega⟩ : Fin (t i)) := Fin.ext eq
  rw [e]

private theorem potentialsWithTablesStrong_aux_branches_code {Ω : Type} {E : Env Ω}
    {t : Ω → ℕ} {s : ∀ i, Fin (t i) → ℕ} (lengths : SP E fun i ↦ .indices (s i)) (b : ℕ) :
    SP E fun i ↦ .list .indices (potentialsWithTablesStrong_aux_branches (s i) b) := by
  induction b with
  | zero =>
    have zero : SP E fun i ↦ .indices (0 : Fin (t i) → ℕ) :=
      lengths.len.vec fun D _ _ ↦ Run.zero D
    exact zero.singleton (a := fun i ↦ (0 : Fin (t i) → ℕ)) (e := fun _ ↦ .indices)
  | succ b ih =>
    have slots := potentialsWithTablesStrong_aux_slots_code lengths
    refine ih.append ((ih.product slots).listMap
      (f := fun _ ↦ potentialsWithTablesStrong_aux_write)
      (d := fun _ ↦ .indices) fun D l arg ↦ ?_)
    refine arg.fst.len.vec fun V k index ↦ ?_
    have old := (arg.fst.pull k).get (i := Sigma.snd) index
    have same := index.eqFin (arg.snd.fst.pull k)
    exact same.iteIdx ((arg.snd.snd.pull k).add (Run.one V)) old

end Exceptions

/-- Data for one choice of exceptional options. The linear system and
the negated profit are the only data passed to the listing program. -/
private structure potentialsWithTablesStrong_aux_system (P : Potentials n m t)
    (d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size) where
  S : Finset (Fin t)
  z : P.Solution
  N : ℕ
  M : ℕ
  R : Readings N M
  c : Fin N → ℤ
  e : Fin n ↪ Fin N
  pick : (j : Fin t) → Triple → Fin (P.C j).size
  fee : Fin t → (Fin n → ℤ) → ℚ → Prop
  bill : (Fin N → ℤ) → Fin t → ℚ
  which : potentialsWithTablesStrong_aux_choice P d S z pick
  expansion : potentialsWithTablesStrong_aux_expansion P S z R c e fee bill
  sites : ∃ (D : Fin t → Set (Fin N)) (s : Fin t → Fin N → ℤˣ),
    (∀ x, x ∉ Set.range e → ∀ i j, x ∈ D i → x ∈ D j → i = j) ∧
    (∀ j v, e v ∈ D j → some (v,s j (e v)) ∈ Set.range (P.y j)) ∧
    ∀ a x y, (linkGraph R.A Fin.elim0).Joins a x y →
      (∃ b v w, e v = x ∧ e w = y ∧ (linkGraph P.bounds.A P.y).Joins b v w ∧
        (linkGraph P.bounds.A P.y).σ b = (linkGraph R.A Fin.elim0).σ a) ∨
      ∃ j, x ∈ D j ∧ y ∈ D j ∧ (linkGraph R.A Fin.elim0).σ a = s j x * s j y
  old : ∀ x ∈ R.Q, x ∘ e ∈ P.bounds.Q
  ranges : ∀ j, ∃ l u : Triple,
      (∀ ξ, ξ ∈ (P.C j).domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u) ∧
      ∀ x ∈ R.Q, ∀ i, (l i : ℝ) ≤ potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ e) i ∧
        potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ e) i ≤ (u i : ℝ)
  anchored : ∀ k, k ∉ Set.range e → potentialsWithTablesStrong_aux_anchored P R e k
  widths : ∀ i l, R.lower i = some l → R.upper i - l ≤ (M : ℤ)
  read : Fin t → Matrix (Fin 3) (Fin N) ℤ
  traceEq : ∀ j y, read j *ᵥ y = trace (P.y j) (y ∘ e)

private def potentialsWithTablesStrong_aux_decode {P : Potentials n m t}
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    (B : potentialsWithTablesStrong_aux_system P d) (y : Fin B.N → ℤ) : P.Solution :=
  potentialsWithTablesStrong_aux_project P B.pick (y ∘ B.e)

private def potentialsWithTablesStrong_aux_query {P : Potentials n m t}
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    (B : potentialsWithTablesStrong_aux_system P d) : Value :=
  .pair B.R.systemInput (.integerVector B.c)

private def potentialsWithTablesStrong_aux_reply {P : Potentials n m t}
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    (g ν : ℕ) (B : potentialsWithTablesStrong_aux_system P d) (out : Value) :=
  ∃ ys : List (Fin B.N → ℤ), out = .ofList .integerVector ys ∧
    (∀ y ∈ ys, P.Feasible (potentialsWithTablesStrong_aux_decode B y)) ∧
    (∀ w, P.Feasible w → potentialsWithTables_aux_exceptions P d w ⊆ B.S →
      (∀ j ∈ B.S, B.z.2 j = w.2 j) →
      ∀ xs, (∀ y ∈ ys, potentialsWithTablesStrong_aux_decode B y ∈ xs) →
        potentialsWithTables_aux_branch P g ν xs w)

/-- For each branch, retain the old coordinate indices, the trace maps,
and one Boolean per option. Precisely the designated position at a trace
passes the Boolean test. -/
private def potentialsWithTablesStrong_aux_key {P : Potentials n m t}
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    (B : potentialsWithTablesStrong_aux_system P d) : Value :=
  .pair (.indices fun i ↦ (B.e i).val) (.vec t fun j ↦ .pair (.integerMatrix (B.read j))
    (.vec (P.C j).size fun k ↦ .pair (.integerVector ((P.C j).entry k).q)
      (.bit (decide (B.pick j ((P.C j).entry k).q = k)))))

private theorem potentialsWithTablesStrong_aux_index {Ω : Type} {E : Env Ω}
    {C : Ω → TraceTable ℕ} {ξ : Ω → Triple} {select : ∀ i, Triple → Fin (C i).size}
    (options : SP E fun i ↦ .vec (C i).size fun k ↦
      .pair (.integerVector ((C i).entry k).q) (.bit (decide (select i ((C i).entry k).q = k))))
    (value : SP E fun i ↦ .integerVector (ξ i))
    (ok : ∀ i, ξ i = ((C i).entry (select i (ξ i))).q) :
    SP E fun i ↦ .idx (select i (ξ i)).val := by
  let R := fun i k ↦ ((C i).entry k).q = ξ i ∧ select i ((C i).entry k).q = k
  have existsKey (i) : ∃ k, R i k :=
    ⟨select i (ξ i),(ok i).symm,congrArg (select i) (ok i).symm⟩
  refine (options.len.selectIndex (R := R) existsKey ?_).congr fun i ↦ ?_
  · intro F l index
    have row := (options.pull l).get (i := Sigma.snd) index
    exact (potentialsWithTablesStrong_aux_compare row.fst (value.pull l)).conj row.snd
  have found := pick_spec (existsKey i)
  have eq : pick (existsKey i) = select i (ξ i) := found.2.symm.trans (congrArg _ found.1)
  rw [eq]

private theorem potentialsWithTablesStrong_aux_read {Ω : Type} {E : Env Ω}
    {N : Ω → ℕ} {A : ∀ u, Matrix (Fin 3) (Fin (N u)) ℤ} {y : ∀ u, Fin (N u) → ℤ}
    (rows : SP E fun u ↦ .integerMatrix (A u)) (input : SP E fun u ↦ .integerVector (y u)) :
    SP E fun u ↦ .integerVector (A u *ᵥ y u) := by
  have mat : SP E fun u ↦ .mat (overQ (A u)) := rows
  have vec : SP E fun u ↦ .rats (intVec ℚ (y u)) := input
  refine (mat.mulVec vec).congr fun u ↦ ?_
  exact congrArg Value.rats (funext ((Int.castRingHom ℚ).map_mulVec (A u) (y u))).symm

private theorem potentialsWithTablesStrong_aux_reconstruct {Ω : Type} {E : Env Ω}
    {n m t : Ω → ℕ} {P : ∀ u, Potentials (n u) (m u) (t u)}
    {d : ∀ u, (j : Fin (t u)) → Fin ((P u).C j).size → Fin ((P u).C j).size}
    (B : ∀ u, potentialsWithTablesStrong_aux_system (P u) (d u))
    (y : ∀ u, Fin (B u).N → ℤ)
    (key : SP E fun u ↦ potentialsWithTablesStrong_aux_key (B u))
    (input : SP E fun u ↦ .integerVector (y u))
    (ok : ∀ u, (P u).Feasible (potentialsWithTablesStrong_aux_decode (B u) (y u))) :
    SP E fun u ↦ (P u).output (potentialsWithTablesStrong_aux_decode (B u) (y u)) := by
  have coords : SP E fun u ↦ .integerVector (y u ∘ (B u).e) := by
    refine key.fst.len.vec fun F l index ↦ ?_
    have k := (key.fst.pull l).get (i := Sigma.snd) index
    exact (input.pull l).get (i := fun i ↦ (B i.1).e i.2) k
  refine coords.both (Q := fun _ _ ↦ True) (key.snd.len.vec fun F l j ↦ ?_)
  have tab := (key.snd.pull l).get (i := Sigma.snd) j
  have val := potentialsWithTablesStrong_aux_read
    (A := fun i : Steps t ↦ (B i.1).read i.2) tab.fst (input.pull l)
  have value : SP F fun i ↦ .integerVector
      (trace ((P i.1).y i.2) (y i.1 ∘ (B i.1).e)) := by
    refine val.congr fun i ↦ ?_
    rw [(B i.1).traceEq]
  exact potentialsWithTablesStrong_aux_index (C := fun i : Steps t ↦ (P i.1).C i.2)
    (select := fun i ↦ (B i.1).pick i.2) tab.snd value (fun i ↦ (ok i.1).2 i.2)

private theorem potentialsWithTablesStrong_aux_map {Ω : Type} {E : Env Ω}
    {n m t : Ω → ℕ} {P : ∀ u, Potentials (n u) (m u) (t u)}
    {d : ∀ u, (j : Fin (t u)) → Fin ((P u).C j).size → Fin ((P u).C j).size}
    (B : ∀ u, potentialsWithTablesStrong_aux_system (P u) (d u))
    (ys : ∀ u, List (Fin (B u).N → ℤ))
    (key : SP E fun u ↦ potentialsWithTablesStrong_aux_key (B u))
    (list : SP E fun u ↦ .list .integerVector (ys u))
    (ok : ∀ u, ∀ y ∈ ys u, (P u).Feasible (potentialsWithTablesStrong_aux_decode (B u) y)) :
    SP E fun u ↦ .list (P u).output ((ys u).map (potentialsWithTablesStrong_aux_decode (B u))) := by
  refine list.listMap (x := ys) (e := fun _ ↦ .integerVector) (d := fun i ↦ (P i).output)
    (f := fun i ↦ potentialsWithTablesStrong_aux_decode (B i)) fun V k row ↦ ?_
  exact potentialsWithTablesStrong_aux_reconstruct (E := V)
    (P := fun i ↦ P i.1) (d := fun i ↦ d i.1) (fun i ↦ B i.1)
    (fun i ↦ (ys i.1).get i.2) (key.pull k) row
    (fun i ↦ ok i.1 _ ((ys i.1).get_mem i.2))

private theorem potentialsWithTablesStrong_aux_output {Ω : Type} {E : Env Ω}
    {n m t r : Ω → ℕ} {P : ∀ u, Potentials (n u) (m u) (t u)}
    {d : ∀ u, (j : Fin (t u)) → Fin ((P u).C j).size → Fin ((P u).C j).size}
    (B : ∀ u, Fin (r u) → potentialsWithTablesStrong_aux_system (P u) (d u))
    (ys : ∀ u i, List (Fin (B u i).N → ℤ))
    (key : Act E fun u ↦ start (.vec (r u) fun i ↦ potentialsWithTablesStrong_aux_key (B u i)))
    (answers : Act E fun u ↦ .vec (r u) fun i ↦ .ofList .integerVector (ys u i))
    (ok : ∀ u i, ∀ y ∈ ys u i, (P u).Feasible (potentialsWithTablesStrong_aux_decode (B u i) y)) :
    Act E (fun u ↦ .vec (r u) fun i ↦ .ofList (P u).output
      ((ys u i).map (potentialsWithTablesStrong_aux_decode (B u i)))) := by
  refine mapAct key.fst (key.snd.pair answers) fun F both ↦ ?_
  refine both.snd.len.vec fun D l index ↦ ?_
  have data := (both.fst.pull l).get (i := Sigma.snd) index
  have list := (both.snd.pull l).get (i := Sigma.snd) index
  exact potentialsWithTablesStrong_aux_map (E := D) (P := fun i ↦ P i.1)
    (d := fun i ↦ d i.1) (fun i ↦ B i.1 i.2) (fun i ↦ ys i.1 i.2)
    data list (fun i ↦ ok i.1 i.2)

private theorem potentialsWithTablesStrong_aux_combine {q b g ν : ℕ} {Ω : Type} {E : Env Ω}
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (I : Ω → potentialsWithTablesStrong_aux_problem q)
    (d : ∀ u, (j : Fin (I u).t) → Fin ((I u).P.C j).size → Fin ((I u).P.C j).size)
    (hd : ∀ u, potentialsWithTables_aux_default (I u).P (d u))
    (r : Ω → ℕ) (B : ∀ u, Fin (r u) → potentialsWithTablesStrong_aux_system (I u).P (d u))
    (cover : ∀ u w, (I u).P.Feasible w →
      (potentialsWithTables_aux_exceptions (I u).P (d u) w).card ≤ b →
      ∃ i, potentialsWithTables_aux_exceptions (I u).P (d u) w ⊆ (B u i).S ∧
        ∀ j ∈ (B u i).S, (B u i).z.2 j = w.2 j)
    (saved : Act E (fun u ↦ start (.vec (r u) fun i ↦ potentialsWithTablesStrong_aux_key (B u i))))
    (inputs : Act E (fun u ↦ .vec (r u) fun i ↦ start (potentialsWithTablesStrong_aux_query (B u i)))) :
    ProgramBounds.ComputesProgram E (fun u ↦ potentialsWithTablesStrong_aux_post (I u).P b g ν) := by
  obtain ⟨pairs,dp,ep,listPairs⟩ := potentialsWithTablesStrong_aux_run q g ν hg hν
  have batch : ProgramBounds.ComputesProgram E fun u out ↦
      ∃ y : Fin (r u) → Value, out = .vec (r u) y ∧
        ∀ i, potentialsWithTablesStrong_aux_reply g ν (B u i) (y i) := by
    refine potentialsWithTablesStrong_aux_batch (q := pairs) (d := dp) (e := ep)
      (s := fun u i ↦ (B u i).N + (B u i).M) inputs ?_ ?_
    · intro u i
      simp only [start,potentialsWithTablesStrong_aux_query,Readings.systemInput,Value.words,
        Value.integerVector,Value.rats_words]
      omega
    intro u i
    let A := B u i
    have bounded := potentialsWithTablesStrong_aux_bounded (I u).P A.R A.e (I u).bounded
      A.old A.ranges A.anchored
    exact listPairs (I u).P (d u) A.S A.z A.R A.c A.e A.pick A.fee A.bill (hd u)
      A.which A.expansion (I u).packed A.sites bounded A.widths
  refine ProgramBounds.recover saved batch fun y valid D _ _ args reply ↦ ?_
  choose v eq ok using valid
  choose ys code feas best using ok
  have answers := potentialsWithTablesStrong_aux_output B ys args (actCongr reply (fun u ↦
    (eq u).trans (congrArg (Value.vec (r u)) (funext (code u))))) feas
  let L := fun u ↦ List.ofFn fun i ↦ (ys u i).map (potentialsWithTablesStrong_aux_decode (B u i))
  have out : Act D (fun u ↦ .ofList (I u).P.output (L u).flatten) := by
    refine mapAct args.fst answers fun F data ↦ ?_
    apply stableSetsWithPackingCertificate_aux_data.stableSetsWithPackingCertificate_aux_flatten (X := L) (enc := fun u ↦ (I u).P.output)
    refine data.congr fun u ↦ Value.vec_eq (by simp [L]) ?_
    intro i j same
    simp only [L,List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    exact congrArg (fun k ↦ (ys u k).map (potentialsWithTablesStrong_aux_decode (B u k)))
      (Fin.ext same)
  refine nearSignedBlocks_aux_return out fun u ↦ ⟨(L u).flatten,rfl,?_,d u,hd u,?_⟩
  · intro z hz
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact feas u i x hx
  intro w hw few
  obtain ⟨i,all,same⟩ := cover u w hw few
  refine best u i w hw all same _ fun x hx ↦ List.mem_flatten.mpr ?_
  exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

/-- An empty domain excludes all solutions. Detect it from the lengths of
the option arrays, before requesting any networks. -/
private theorem potentialsWithTablesStrong_aux_start {q b g ν : ℕ}
    (more : ∀ {Ω : Type} {E : Env Ω} (I : Ω → potentialsWithTablesStrong_aux_problem q),
      Act E (fun u ↦ start (I u).P.systemInput) →
      (∀ u j, ((I u).P.C j).domain.Nonempty) →
      ∀ (net : ∀ u, Fin (I u).t → Value), Act E (fun u ↦ .vec (I u).t (net u)) →
      (∀ u j, potentialsWithTablesStrong_aux_rep ((I u).P.C j) (net u j)) →
      ProgramBounds.ComputesProgram E (fun u ↦ potentialsWithTablesStrong_aux_post (I u).P b g ν)) :
    ∃ (program : Program) (d e : ℕ), ∀ i : potentialsWithTablesStrong_aux_problem q,
      StrongRun program d e (potentialsWithTablesStrong_aux_size i) i.P.systemInput
        (potentialsWithTablesStrong_aux_post i.P b g ν) := by
  let Ω := potentialsWithTablesStrong_aux_problem q
  let src := fun i : Ω ↦ start i.P.systemInput
  let E := make potentialsWithTablesStrong_aux_size src (potentialsWithTablesStrong_aux_words q)
  let C := fun i : Ω ↦ ∀ j, (i.P.C j).domain.Nonempty
  have input : Act E (fun u ↦ start u.P.systemInput) := Act.arg E rfl
  have test : Act E (fun i ↦ .bit (decide (C i))) := by
    refine mapAct input.fst input fun D data ↦ ?_
    have tables := data.snd.snd.snd
    refine (tables.len.all (R := fun i j ↦ 0 < (i.P.C j).size) ?_).iff ?_
    · intro V lift index
      exact (Run.zero V).lt ((tables.pull lift).get (i := Sigma.snd) index).snd.len
    intro i
    simp only [C,TraceTable.domain,Finset.image_nonempty,Finset.univ_nonempty_iff,Fin.pos_iff_nonempty]
  suffices sol : ProgramBounds.ComputesProgram E
      (fun i ↦ potentialsWithTablesStrong_aux_post i.P b g ν) by
    obtain ⟨program,t,y,exec,calls,time,⟨e,bits⟩,ok⟩ := sol
    obtain ⟨d,hd⟩ := time.bound
    exact ⟨program,d,e,fun i ↦ ⟨t i,y i,exec i,calls i,hd i,bits i (src i).width le_rfl,ok i⟩⟩
  refine potentialsWithTablesStrong_aux_split test ?_ ?_
  · have networks := potentialsWithTablesStrong_aux_networks
      (fun i : {i : Ω // C i} ↦ i.val.P) (actOn input C)
      (fun i ↦ i.val.tables) (fun i ↦ i.property)
    refine ProgramBounds.recover (actOn input C) networks fun y ok D _ _ args reply ↦ ?_
    choose net eq h using ok
    exact more Subtype.val args (fun u ↦ u.property) net (actCongr reply eq) h
  have arg := actOn input (fun i ↦ ¬ C i)
  have nil : Act (E.on fun i ↦ ¬ C i) (fun i ↦ .ofList i.val.P.output []) :=
    mapAct arg.fst arg fun D _ ↦ Run.nil D (fun i ↦ i.val.P.output)
  refine nearSignedBlocks_aux_return nil fun i ↦ ?_
  obtain ⟨d,hd,_⟩ := potentialsWithTablesStrong_aux_first i.val.P
  refine ⟨[],rfl,by simp,d,hd,fun z _ _ ↦ ?_⟩
  exact (i.property fun j ↦ ⟨_,mem_image_of_mem _ (mem_univ (z.2 j))⟩).elim

/-- One expansion is determined by the instance, the networks and the
array of fixed positions. The choice of the variables of the extended
system is independent of the environment used to evaluate these arrays. -/
private def potentialsWithTablesStrong_aux_build (q : ℕ) : Prop :=
  ∀ {Ω : Type} (I : Ω → potentialsWithTablesStrong_aux_problem q)
    (d : ∀ u, (j : Fin (I u).t) → Fin ((I u).P.C j).size → Fin ((I u).P.C j).size),
    (∀ u, potentialsWithTables_aux_default (I u).P (d u)) →
    (∀ u j i, d u j i ∈ potentialsWithTablesStrong_aux_kept ((I u).P.C j)) →
    (∀ u j, ((I u).P.C j).domain.Nonempty) →
    ∀ (net : ∀ u, Fin (I u).t → Value),
    (∀ u j, potentialsWithTablesStrong_aux_rep ((I u).P.C j) (net u j)) →
    ∀ (a : ∀ u, Fin (I u).t → ℕ), (∀ u j, a u j ≤ ((I u).P.C j).size) →
    ∃ B : ∀ u, potentialsWithTablesStrong_aux_system (I u).P (d u),
      (∀ u j, j ∈ (B u).S ↔ 0 < a u j) ∧
      (∀ u j, j ∈ (B u).S → ((B u).z.2 j).val + 1 = a u j) ∧
      ∀ E : Env Ω, SP E (fun u ↦ (I u).P.systemInput) →
        SP E (fun u ↦ .vec (I u).t (net u)) → SP E (fun u ↦ .indices (a u)) →
        SP E (fun u ↦ potentialsWithTablesStrong_aux_key (B u)) ∧
        SP E (fun u ↦ potentialsWithTablesStrong_aux_query (B u))

private theorem potentialsWithTablesStrong_aux_drive {q g ν : ℕ} (b : ℕ)
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (build : potentialsWithTablesStrong_aux_build q) :
    ∃ (program : Program) (d e : ℕ), ∀ i : potentialsWithTablesStrong_aux_problem q,
      StrongRun program d e (potentialsWithTablesStrong_aux_size i) i.P.systemInput
        (potentialsWithTablesStrong_aux_post i.P b g ν) := by
  refine potentialsWithTablesStrong_aux_start ?_
  intro Ω E I input nonempty net data valid
  choose d hd kept using fun u ↦ potentialsWithTablesStrong_aux_first (I u).P
  let size := fun u j ↦ ((I u).P.C j).size
  let L := fun u ↦ potentialsWithTablesStrong_aux_branches (size u) b
  let r := fun u ↦ (L u).length
  let a := fun i : Steps r ↦ (L i.1).get i.2
  have legal (i : Steps r) : ∀ j, a i j ≤ size i.1 j :=
    potentialsWithTablesStrong_aux_legal ((L i.1).get_mem i.2)
  obtain ⟨T,marked,chosen,encode⟩ := build (fun i : Steps r ↦ I i.1) (fun i ↦ d i.1)
    (fun i ↦ hd i.1) (fun i ↦ kept i.1) (fun i ↦ nonempty i.1) (fun i ↦ net i.1)
    (fun i ↦ valid i.1) a legal
  let B := fun u j ↦ T ⟨u,j⟩
  have arrays : Act E (fun u ↦ .list .indices (L u)) := by
    refine mapAct input.fst input.snd fun D src ↦ ?_
    refine potentialsWithTablesStrong_aux_branches_code (s := size) ?_ b
    have tables := src.snd.snd
    refine tables.len.vec fun F l j ↦ ?_
    exact ((tables.pull l).get (i := Sigma.snd) j).snd.len
  have source := input.pair (data.pair arrays)
  have keys : Act E (fun u ↦ .vec (r u) fun j ↦ potentialsWithTablesStrong_aux_key (B u j)) := by
    refine mapAct input.fst source fun D src ↦ ?_
    refine src.snd.snd.len.vec fun F l j ↦ ?_
    exact (encode F (src.fst.snd.pull l) (src.snd.fst.pull l)
      ((src.snd.snd.pull l).get (i := Sigma.snd) j)).1
  have queries : Act E (fun u ↦ .vec (r u) fun j ↦ start (potentialsWithTablesStrong_aux_query (B u j))) := by
    refine mapAct input.fst source fun D src ↦ ?_
    refine src.snd.snd.len.vec fun F l j ↦ ?_
    exact (src.fst.fst.pull l).both ((encode F (src.fst.snd.pull l) (src.snd.fst.pull l)
      ((src.snd.snd.pull l).get (i := Sigma.snd) j)).2)
  refine potentialsWithTablesStrong_aux_combine hg hν I d hd r B ?_ (input.fst.pair keys) queries
  intro u w hw small
  let S := potentialsWithTables_aux_exceptions (I u).P (d u) w
  obtain ⟨v,mem,eq,off⟩ := potentialsWithTablesStrong_aux_cover (size u) b w.2 S small
  obtain ⟨j,get⟩ := List.mem_iff_get.mp mem
  refine ⟨j,?_,?_⟩
  · intro k hk
    apply (marked ⟨u,j⟩ k).mpr
    change 0 < (L u).get j k
    rw [get,eq k hk]
    exact Nat.succ_pos _
  intro k hk
  have fix := chosen ⟨u,j⟩ k hk
  change ((B u j).z.2 k).val + 1 = (L u).get j k at fix
  rw [get] at fix
  have inside : k ∈ S := by
    by_contra outside
    rw [off k outside] at fix
    exact Nat.succ_ne_zero _ fix
  exact Fin.ext (Nat.succ.inj (fix.trans (eq k inside)))

open GroupConstrainedIP.OrdinaryOptimization
open private optimizationWithoutLabel_aux_sum optimizationWithoutLabel_aux_arr
    optimizationWithoutLabel_aux_both optimizationWithoutLabel_aux_grid
  from GroupOptimization.GroupConstrainedIP.Lemmas.SplittingAndOptimization

local infixr:66 " ⊞ₒ " => optimizationWithoutLabel_aux_sum

namespace potentialsWithTablesStrong_aux_install

variable {P : Potentials n m t} (D : potentialsWithTablesStrong_aux_install P)

private abbrev numRows := m + ((∑ j, (D.L j).m) + (t * 3 + (∑ j, (P.C j).size) * 3))

private abbrev Rows := Fin m ⊕ ((j : Fin t) × Fin (D.L j).m) ⊕
  (Fin t × Fin 3) ⊕ (((j : Fin t) × Fin (P.C j).size) × Fin 3)

private def row : D.Rows ≃ Fin D.numRows :=
  Equiv.refl _ ⊞ₒ finSigmaFinEquiv ⊞ₒ finProdFinEquiv ⊞ₒ
    (Equiv.prodCongr finSigmaFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def vertex (j : Fin t) : Fin (D.L j).n ↪ Fin D.V :=
  ⟨fun i ↦ D.col (.inr ⟨j,i⟩),fun _ _ h ↦ by
    simpa using Sum.inr.inj (D.col.injective h)⟩

private def term (j : Fin t) (i : Fin 3) := D.vertex j ((D.L j).terminal i)

private theorem separate (j : Fin t) (v : Fin (D.L j).n) (w : Fin n) :
    D.vertex j v ≠ D.e w := fun h ↦ Sum.inr_ne_inl (D.col.injective h)

private def pad (x : Fin n → ℤ) : Fin D.V → ℤ :=
  fun k ↦ Sum.elim x (fun _ ↦ 0) (D.col.symm k)

private theorem pad_old (x : Fin n → ℤ) (v : Fin n) : D.pad x (D.e v) = x v := by
  change Sum.elim x (fun _ ↦ 0) (D.col.symm (D.col (.inl v))) = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem pad_new (x : Fin n → ℤ) (j : Fin t) (v : Fin (D.L j).n) :
    D.pad x (D.vertex j v) = 0 := by
  change Sum.elim x (fun _ ↦ 0) (D.col.symm (D.col (.inr ⟨j,v⟩))) = _
  rw [Equiv.symm_apply_apply]; rfl

private def delta {N : ℕ} (v w : Fin N) : Fin N → ℤ :=
  signedUnit v 1 - signedUnit w 1

private def traceRow (j : Fin t) (i : Fin 3) : Fin D.V → ℤ :=
  delta (D.term j i) (D.term j (i+1))

private def joinRow (j : Fin t) (i : Fin 3) : Fin D.V → ℤ :=
  signedUnit (D.term j i) 1 - D.placed (P.y j (i-1))

private def arcRow (j : Fin t) (a : Fin (D.L j).m) : Fin D.V → ℤ :=
  delta (D.vertex j ((D.L j).D.head a)) (D.vertex j ((D.L j).D.tail a))

private def coeff : D.Rows → Fin D.V → ℤ
  | .inl i => D.pad (P.bounds.A i)
  | .inr (.inl ⟨j,a⟩) => D.arcRow j a
  | .inr (.inr (.inl (j,i))) => D.joinRow j i
  | .inr (.inr (.inr (⟨j,_⟩,i))) => D.traceRow j i

private def fix (j : Fin t) := ((P.C j).entry (D.z.2 j)).q

private def edge (f : Fin t → Triple) (j : Fin t) (i : Fin 3) :=
  if j ∈ D.S then D.fix j i else f j i

private def upper : D.Rows → ℤ
  | .inl i => P.bounds.upper i
  | .inr (.inl ⟨j,a⟩) => (D.L j).upper a
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (⟨j,_⟩,i))) => D.edge D.hi j i

private def lower : D.Rows → Option ℤ
  | .inl _ => none
  | .inr (.inl ⟨j,a⟩) => some ((D.L j).lower a)
  | .inr (.inr (.inl _)) => some 0
  | .inr (.inr (.inr (⟨j,_⟩,i))) => some (D.edge D.lo j i)

private def proper {N : ℕ} (x : Fin N → ℤ) :=
  (∀ i, |x i| ≤ 1) ∧ (Function.support x).ncard ∈ Set.Icc 1 2

private theorem unit_valid {N : ℕ} (v : Fin N) : proper (signedUnit v 1) := by
  have supp : Function.support (signedUnit v 1) = {v} := by
    ext i
    simp [Function.mem_support,signedUnit]
  refine ⟨fun i ↦ ?_,by simp [supp,Set.mem_Icc]⟩
  simp [signedUnit]; split <;> simp

private theorem pair_valid {N : ℕ} {v w : Fin N} (ne : v ≠ w) (s : ℤˣ) :
    proper (signedUnit v 1 - signedUnit w s) := by
  have supp : Function.support (signedUnit v 1 - signedUnit w s) = {v,w} := by
    ext i
    by_cases a : i = v
    · subst i; simp [Function.mem_support,signedUnit,ne]
    by_cases b : i = w
    · subst i; simp [Function.mem_support,signedUnit,a]
    simp [Function.mem_support,signedUnit,a,b]
  refine ⟨fun i ↦ ?_,by simp [supp,Set.ncard_pair ne,Set.mem_Icc]⟩
  by_cases a : i = v
  · subst i; simp [signedUnit,ne]
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    simp [signedUnit,a] <;> split <;> simp

private theorem validRow (r : D.Rows) : proper (D.coeff r) := by
  rcases r with i | (⟨j,a⟩ | (⟨j,i⟩ | ⟨⟨j,k⟩,i⟩))
  · have eq : Function.support (D.pad (P.bounds.A i)) =
        D.e '' Function.support (P.bounds.A i) := by
      ext k
      obtain ⟨v,rfl⟩ := D.col.surjective k
      rcases v with v|⟨j,v⟩
      · change D.pad (P.bounds.A i) (D.e v) ≠ 0 ↔ D.e v ∈ _
        simp [pad_old,Set.mem_image,D.e.injective.eq_iff,Function.mem_support]
      change D.pad (P.bounds.A i) (D.vertex j v) ≠ 0 ↔ D.vertex j v ∈ _
      simp [pad_new,Set.mem_image,fun w ↦ (D.separate j v w).symm]
    refine ⟨?_,?_⟩
    · intro k
      obtain ⟨v,rfl⟩ := D.col.surjective k
      rcases v with v|⟨j,v⟩
      · change |D.pad _ (D.e v)| ≤ 1
        rw [pad_old]
        exact P.bounds.entries i v
      change |D.pad _ (D.vertex j v)| ≤ 1
      simp [pad_new]
    change (Function.support (D.pad (P.bounds.A i))).ncard ∈ _
    rw [eq,Set.ncard_image_of_injective _ D.e.injective]
    exact P.bounds.arity i
  · exact pair_valid ((D.vertex j).injective.ne ((D.valid j).2.1 a).symm) 1
  · change proper (D.joinRow j i)
    unfold joinRow
    cases P.y j (i-1) with
    | none => simpa [placed] using unit_valid (D.term j i)
    | some b => exact pair_valid (D.separate j _ _) b.2
  exact pair_valid ((D.vertex j).injective.ne ((D.L j).terminal.injective.ne
    (show i ≠ i+1 by fin_cases i <;> decide))) 1

private def R : Readings D.V D.numRows where
  A := Matrix.of fun a ↦ D.coeff (D.row.symm a)
  isReading := fun a ↦ D.validRow (D.row.symm a)
  upper := fun a ↦ D.upper (D.row.symm a)
  lower := fun a ↦ D.lower (D.row.symm a)

private theorem widths (a : Fin D.numRows) (l : ℤ) (hl : D.R.lower a = some l) :
    D.R.upper a - l ≤ (D.numRows : ℤ) := by
  change D.lower (D.row.symm a) = some l at hl
  change D.upper (D.row.symm a) - l ≤ _
  generalize D.row.symm a = r at hl ⊢
  rcases r with i | (⟨j,b⟩ | (⟨j,i⟩ | ⟨⟨j,k⟩,i⟩)) <;>
    simp only [lower,upper,Option.some.injEq,reduceCtorEq] at hl ⊢
  · have he := ((D.valid j).2.2.2.2.2 b).2
    have cnt : (D.L j).m ≤ ∑ j, (D.L j).m := single_le_sum (f := fun j ↦ (D.L j).m) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    have := b.isLt
    unfold numRows
    omega
  · omega
  have bound := D.width j i
  have cnt : (P.C j).size ≤ ∑ j, (P.C j).size := single_le_sum (f := fun j ↦ (P.C j).size) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  subst l
  unfold edge numRows
  split <;> omega

private theorem pad_eval (x : Fin D.V → ℝ) (i : Fin m) :
    intVec ℝ (D.pad (P.bounds.A i)) ⬝ᵥ x = (realMat P.bounds.A *ᵥ (x ∘ D.e)) i := by
  unfold dotProduct
  rw [← D.col.sum_comp,Fintype.sum_sum_type,Fintype.sum_sigma]
  change (∑ v, ((D.pad (P.bounds.A i) (D.e v) : ℤ) : ℝ) * x (D.e v)) +
      (∑ j, ∑ v, ((D.pad (P.bounds.A i) (D.vertex j v) : ℤ) : ℝ) * x (D.vertex j v)) = _
  simp only [pad_old,pad_new,Int.cast_zero,zero_mul,sum_const_zero,add_zero]
  rfl

private theorem delta_eval {N : ℕ} (x : Fin N → ℝ) (v w : Fin N) :
    intVec ℝ (delta v w) ⬝ᵥ x = x v - x w := by
  simp [dotProduct,intVec,delta,signedUnit,sub_mul,sum_sub_distrib,ite_mul]

private theorem join_eval (x : Fin D.V → ℝ) (j : Fin t) (i : Fin 3) :
    intVec ℝ (D.joinRow j i) ⬝ᵥ x =
      x (D.term j i) - potentialsWithTablesStrong_aux_realValue (P.y j) (x ∘ D.e) (i-1) := by
  unfold joinRow potentialsWithTablesStrong_aux_realValue
  cases P.y j (i-1) <;> simp [dotProduct,intVec,placed,signedUnit,sub_mul,sum_sub_distrib,ite_mul]

private def ok (x : Fin D.V → ℝ) (r : D.Rows) :=
  intVec ℝ (D.coeff r) ⬝ᵥ x ≤ (D.upper r : ℝ) ∧
    ∀ l, D.lower r = some l → (l : ℝ) ≤ intVec ℝ (D.coeff r) ⬝ᵥ x

private theorem rows_ok (x : Fin D.V → ℝ) : x ∈ D.R.Q ↔ ∀ r, D.ok x r := by
  change (∀ a, D.ok x (D.row.symm a)) ↔ _
  exact (D.row.symm.surjective.forall (p := D.ok x)).symm

private theorem interval (x : Fin D.V → ℝ) (r : D.Rows) {l : ℤ}
    (h : D.lower r = some l) :
    D.ok x r ↔ (l : ℝ) ≤ intVec ℝ (D.coeff r) ⬝ᵥ x ∧
        intVec ℝ (D.coeff r) ⬝ᵥ x ≤ (D.upper r : ℝ) := by
  simp only [ok,h,Option.some.injEq,forall_eq',and_comm]

private def diff {A : Type} [Sub A] (x : Fin D.V → A) (j : Fin t) (b : Fin (D.L j).m) :=
  x (D.vertex j ((D.L j).D.head b)) - x (D.vertex j ((D.L j).D.tail b))

private def gap {A : Type} [Sub A] (x : Fin D.V → A) (j : Fin t) (i : Fin 3) :=
  x (D.term j i) - x (D.term j (i+1))

private theorem spec (x : Fin D.V → ℝ) : x ∈ D.R.Q ↔
    (x ∘ D.e) ∈ P.bounds.Q ∧
    (∀ j b, ((D.L j).lower b : ℝ) ≤ D.diff x j b ∧ D.diff x j b ≤ ((D.L j).upper b : ℝ)) ∧
    (∀ j i, x (D.term j i) = potentialsWithTablesStrong_aux_realValue (P.y j) (x ∘ D.e) (i-1)) ∧
    ∀ j i, (D.edge D.lo j i : ℝ) ≤ D.gap x j i ∧ D.gap x j i ≤ D.edge D.hi j i := by
  have old (i : Fin m) : D.ok x (.inl i) ↔
      (realMat P.bounds.A *ᵥ (x ∘ D.e)) i ≤ P.bounds.upper i ∧
        ∀ a, P.bounds.lower i = some a → (a : ℝ) ≤ (realMat P.bounds.A *ᵥ (x ∘ D.e)) i := by
    simp only [ok,coeff,D.pad_eval,upper,lower,P.upperOnly]
  have arc (j : Fin t) (b : Fin (D.L j).m) : D.ok x (.inr (.inl ⟨j,b⟩)) ↔
      ((D.L j).lower b : ℝ) ≤ D.diff x j b ∧ D.diff x j b ≤ ((D.L j).upper b : ℝ) := by
    rw [D.interval x _ (l := (D.L j).lower b) rfl]
    simp only [coeff,arcRow,delta_eval,upper,diff]
  have pin (j : Fin t) (i : Fin 3) : D.ok x (.inr (.inr (.inl (j,i)))) ↔
      x (D.term j i) = potentialsWithTablesStrong_aux_realValue (P.y j) (x ∘ D.e) (i-1) := by
    rw [D.interval x _ (l := 0) rfl]
    simp only [coeff,join_eval,upper,Int.cast_zero,← le_antisymm_iff,eq_comm (a := (0:ℝ)),sub_eq_zero]
  have tr (j : Fin t) (k : Fin (P.C j).size) (i : Fin 3) :
      D.ok x (.inr (.inr (.inr (⟨j,k⟩,i)))) ↔
      (D.edge D.lo j i : ℝ) ≤ D.gap x j i ∧ D.gap x j i ≤ D.edge D.hi j i := by
    rw [D.interval x _ (l := D.edge D.lo j i) rfl]
    simp only [coeff,traceRow,delta_eval,upper,gap]
  rw [rows_ok]
  constructor
  · intro h
    exact ⟨fun i ↦ (old i).mp (h _),fun j b ↦ (arc j b).mp (h _),
      fun j i ↦ (pin j i).mp (h _),fun j i ↦ (tr j (D.z.2 j) i).mp (h _)⟩
  rintro ⟨a,b,c,d⟩ (i | (⟨j,w⟩ | (⟨j,i⟩ | ⟨⟨j,k⟩,i⟩)))
  · exact (old i).mpr (a i)
  · exact (arc _ _).mpr (b j w)
  · exact (pin _ _).mpr (c j i)
  exact (tr _ _ _).mpr (d j i)

private theorem inside (j : Fin t) : D.fix j ∈ (P.C j).domain :=
  mem_image_of_mem _ (mem_univ _)

private theorem ranges (j : Fin t) (x : Fin D.V → ℝ) (hx : x ∈ D.R.Q) (i : Fin 3) :
    (D.lo j i : ℝ) ≤ potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ D.e) i ∧
    potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ D.e) i ≤ (D.hi j i : ℝ) := by
  obtain ⟨_,_,placed,values⟩ := (D.spec x).mp hx
  have eq : potentialsWithTablesStrong_aux_realTrace (P.y j) (x ∘ D.e) i = D.gap x j i := by
    unfold gap
    rw [placed,placed]
    fin_cases i <;> rfl
  rw [eq]
  have h := values j i
  by_cases fixed : j ∈ D.S
  · simp only [edge,fixed,↓reduceIte] at h
    obtain ⟨_,lo,hi⟩ := (D.box j _).mp (D.inside j)
    exact ⟨le_trans (Int.cast_le.mpr (lo i)) h.1,h.2.trans (Int.cast_le.mpr (hi i))⟩
  simpa only [edge,fixed,↓reduceIte] using h

private theorem anchor (k : Fin D.V) (outside : k ∉ Set.range D.e) :
    potentialsWithTablesStrong_aux_anchored P D.R D.e k := by
  obtain ⟨v,rfl⟩ := D.col.surjective k
  rcases v with i|⟨j,v⟩
  · exact (outside ⟨i,rfl⟩).elim
  refine ⟨j,0,_,_,(D.L j).D,(D.L j).lower,(D.L j).upper,(D.L j).terminal 1,v,
    fun x ↦ x ∘ D.vertex j,(D.valid j).1,fun x hx ↦ ?_,fun x _ ↦ rfl,
    fun x hx ↦ ((D.spec x).mp hx).2.1 j⟩
  exact ((D.spec x).mp hx).2.2.1 j 1

private theorem integral (x : Fin D.V → ℤ) : intVec ℝ x ∈ D.R.Q ↔
    intVec ℝ (x ∘ D.e) ∈ P.bounds.Q ∧
    (∀ j b, (D.L j).lower b ≤ D.diff x j b ∧ D.diff x j b ≤ (D.L j).upper b) ∧
    (∀ j i, x (D.term j i) = potentialsWithTablesStrong_aux_value (P.y j) (x ∘ D.e) i) ∧
    ∀ j i, D.edge D.lo j i ≤ D.gap x j i ∧ D.gap x j i ≤ D.edge D.hi j i := by
  have atTerm (j : Fin t) (i : Fin 3) :
      potentialsWithTablesStrong_aux_realValue (P.y j) (intVec ℝ x ∘ D.e) (i-1) =
        (potentialsWithTablesStrong_aux_value (P.y j) (x ∘ D.e) i : ℝ) := by
    unfold potentialsWithTablesStrong_aux_realValue potentialsWithTablesStrong_aux_value
    cases P.y j (i-1) <;> simp [intVec]
  rw [spec]
  simp only [atTerm]
  simp only [diff,gap,intVec,Function.comp_def,← Int.cast_sub,Int.cast_le,Int.cast_inj]
  rfl

private theorem gap_eq (x : Fin D.V → ℤ) (j : Fin t)
    (pins : ∀ i, x (D.term j i) = potentialsWithTablesStrong_aux_value (P.y j) (x ∘ D.e) i) (i : Fin 3) :
    D.gap x j i = trace (P.y j) (x ∘ D.e) i := by
  unfold gap
  rw [pins,pins]
  exact (potentialsWithTablesStrong_aux_trace _ _).2 i

private theorem readings (j : Fin t) (i : Fin 3) :
    ∃ a : {a // (D.R.lower a).isSome}, ∀ x : Fin D.V → ℤ,
      intVec ℝ x ∈ D.R.Q → trace (P.y j) (x ∘ D.e) i = (D.R.A *ᵥ x) a := by
  let r : D.Rows := .inr (.inr (.inr (⟨j,D.z.2 j⟩,i)))
  have h : (D.R.lower (D.row r)).isSome := by
    change (D.lower (D.row.symm (D.row r))).isSome
    rw [Equiv.symm_apply_apply]; rfl
  refine ⟨⟨D.row r,h⟩,fun x hx ↦ ?_⟩
  change _ = D.coeff (D.row.symm (D.row r)) ⬝ᵥ x
  rw [Equiv.symm_apply_apply,← D.gap_eq x j (((D.integral x).mp hx).2.2.1 j)]
  change D.gap x j i = D.traceRow j i ⬝ᵥ x
  simp [traceRow,gap,delta,dotProduct,signedUnit,sub_mul,sum_sub_distrib,ite_mul]

private def read (j : Fin t) : Matrix (Fin 3) (Fin D.V) ℤ :=
  Matrix.of fun i ↦ D.placed (P.y j (i-1)) - D.placed (P.y j i)

private theorem read_eq (j : Fin t) (x : Fin D.V → ℤ) :
    D.read j *ᵥ x = trace (P.y j) (x ∘ D.e) := by
  have val (i : Fin 3) : D.placed (P.y j (i-1)) ⬝ᵥ x = potentialsWithTablesStrong_aux_value (P.y j) (x ∘ D.e) i := by
    unfold potentialsWithTablesStrong_aux_value
    cases P.y j (i-1) <;> simp [placed,signedUnit,dotProduct,ite_mul]
  funext i
  change (D.placed (P.y j (i-1)) - D.placed (P.y j i)) ⬝ᵥ x = _
  rw [sub_dotProduct,val,← (potentialsWithTablesStrong_aux_trace _ _).2 i,← val (i+1),add_sub_cancel_right]

private def fee (j : Fin t) (x : Fin n → ℤ) (b : ℚ) :=
  ∃ w, potentialsWithTablesStrong_aux_fixed (D.L j).D (D.L j).terminal (D.L j).lower (D.L j).upper (P.y j) x w ∧
    b = (((D.L j).cost ⬝ᵥ w + D.offset j : ℤ) : ℚ)

private def bill (x : Fin D.V → ℤ) (j : Fin t) : ℚ :=
  if j ∈ D.S then ((P.C j).entry (D.z.2 j)).c else
    (((D.L j).cost ⬝ᵥ D.diff x j + D.offset j : ℤ) : ℚ)

private theorem forward (x : Fin D.V → ℤ) (hx : intVec ℝ x ∈ D.R.Q) :
    potentialsWithTablesStrong_aux_charges P D.S D.z D.fee (x ∘ D.e) (D.bill x) := by
  obtain ⟨old,arcs,pins,bounds⟩ := (D.integral x).mp hx
  refine ⟨old,fun j ↦ ?_⟩
  by_cases h : j ∈ D.S
  · rw [ite_eq_left h]
    refine ⟨funext fun i ↦ ?_,by simp [bill,h]⟩
    rw [← D.gap_eq x j (pins j)]
    have both := bounds j i
    simp only [edge,h,↓reduceIte] at both
    exact both.2.antisymm both.1
  rw [ite_eq_right h]
  exact ⟨D.diff x j,⟨fun b ↦ (arcs j b).1,fun b ↦ (arcs j b).2,
    x ∘ D.vertex j,fun _ ↦ rfl,pins j⟩,by simp [bill,h]⟩

private theorem lift_one (x : Fin n → ℤ) (p : Fin t → ℚ)
    (h : potentialsWithTablesStrong_aux_charges P D.S D.z D.fee x p) (j : Fin t) :
    ∃ w, potentialsWithTablesStrong_aux_fixed (D.L j).D (D.L j).terminal (D.L j).lower (D.L j).upper (P.y j) x w ∧
      ((if j ∈ D.S then ((P.C j).entry (D.z.2 j)).c else
        (((D.L j).cost ⬝ᵥ w + D.offset j : ℤ) : ℚ)) = p j) ∧
      ∀ i, D.edge D.lo j i ≤ trace (P.y j) x i ∧ trace (P.y j) x i ≤ D.edge D.hi j i := by
  have hb := h.2 j
  have spec := D.realizes j (P.y j) x
  by_cases marked : j ∈ D.S
  · rw [ite_eq_left marked] at hb
    have eq : trace (P.y j) x = D.fix j := hb.1
    obtain ⟨w,ok,_⟩ := spec.2 (eq.symm ▸ D.inside j)
    exact ⟨w,ok,by rw [ite_eq_left marked,hb.2],fun i ↦ by simp [edge,marked,eq]⟩
  rw [ite_eq_right marked] at hb
  obtain ⟨w,ok,eq⟩ := hb
  obtain ⟨_,low,high⟩ := (D.box j _).mp (spec.1 w ok).1
  exact ⟨w,ok,by rw [ite_eq_right marked,eq],fun i ↦ by
    simp only [edge,marked,↓reduceIte]
    exact ⟨low i,high i⟩⟩

private theorem backward (x : Fin n → ℤ) (p : Fin t → ℚ)
    (h : potentialsWithTablesStrong_aux_charges P D.S D.z D.fee x p) :
    ∃ u, intVec ℝ u ∈ D.R.Q ∧ u ∘ D.e = x ∧ D.bill u = p := by
  choose w hw price edge using D.lift_one x p h
  choose η arcs pins using fun j ↦ (hw j).2.2
  let y : D.Columns → ℤ := Sum.elim x (fun j ↦ η j.1 j.2)
  let u := y ∘ D.col.symm
  have old : u ∘ D.e = x := by
    funext i
    exact congrArg y (D.col.symm_apply_apply (.inl i))
  have new (j : Fin t) (v : Fin (D.L j).n) : u (D.vertex j v) = η j v :=
    congrArg y (D.col.symm_apply_apply (.inr ⟨j,v⟩))
  have values (j) : D.diff u j = w j := by
    funext b
    rw [diff,new,new,arcs]
  have placed (j i) : u (D.term j i) = potentialsWithTablesStrong_aux_value (P.y j) (u ∘ D.e) i := by
    rw [term,new,pins,old]
  refine ⟨u,(D.integral u).mpr ⟨old.symm ▸ h.1,?_,placed,?_⟩,old,?_⟩
  · intro j b
    rw [values]
    exact ⟨(hw j).1 b,(hw j).2.1 b⟩
  · intro j i
    rw [D.gap_eq _ j (placed j),old]
    exact edge j i
  funext j
  rw [bill,values]
  exact price j

private def toll (j : Fin t) : Fin D.V → ℤ :=
  if j ∈ D.S then 0 else ∑ b, (D.L j).cost b • D.arcRow j b

private def cost : Fin D.V → ℤ :=
  -(D.pad (clearVec P.cost) + (factor P.cost : ℤ) • ∑ j, D.toll j)

private def constantPart (j : Fin t) : ℚ :=
  if j ∈ D.S then ((P.C j).entry (D.z.2 j)).c else (D.offset j : ℚ)

private theorem toll_dot (x : Fin D.V → ℤ) (j : Fin t) :
    ((D.toll j ⬝ᵥ x : ℤ) : ℚ) = D.bill x j - D.constantPart j := by
  by_cases marked : j ∈ D.S
  · simp [toll,bill,constantPart,marked]
  have eq (b : Fin (D.L j).m) : D.arcRow j b ⬝ᵥ x = D.diff x j b := by
    simp [arcRow,diff,delta,signedUnit,dotProduct,sub_mul,sum_sub_distrib,ite_mul]
  simp only [toll,bill,constantPart,marked,↓reduceIte,sum_dotProduct,smul_dotProduct,
    smul_eq_mul,eq,Int.cast_add,add_sub_cancel_right]
  rfl

private theorem original_dot (x : Fin D.V → ℤ) :
    ((D.pad (clearVec P.cost) ⬝ᵥ x : ℤ) : ℚ) =
      (factor P.cost : ℚ) * IP.evaluate P.cost.val (x ∘ D.e) := by
  have eq : D.pad (clearVec P.cost) ⬝ᵥ x = clearVec P.cost ⬝ᵥ (x ∘ D.e) := by
    unfold dotProduct
    rw [← D.col.sum_comp,Fintype.sum_sum_type,Fintype.sum_sigma]
    change (∑ v, D.pad _ (D.e v) * x (D.e v)) +
      (∑ j, ∑ v, D.pad _ (D.vertex j v) * x (D.vertex j v)) = _
    simp only [pad_old,pad_new,zero_mul,sum_const_zero,add_zero]
    rfl
  rw [eq,dotProduct,IP.evaluate,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : ((clearVec P.cost i : ℤ) : ℚ) = (factor P.cost : ℚ) * P.cost.val i :=
    congrFun (cleared P.cost) i
  rw [Int.cast_mul,hi,zsmul_eq_mul]
  ring

private theorem expansion : potentialsWithTablesStrong_aux_expansion P D.S D.z D.R D.cost D.e D.fee D.bill := by
  refine ⟨D.readings,fun j _ ↦ potentialsWithTablesStrong_aux_tariff (P.y j) (D.realizes j),
    D.forward,D.backward,↑(factor P.cost) * ∑ j, D.constantPart j,_,posQ P.cost,?_⟩
  intro x _
  simp only [cost,neg_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
    sum_dotProduct,Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum,
    original_dot,toll_dot,sum_sub_distrib]
  ring

private def used (j : Fin t) (v : Fin n) := ∃ s, some (v,s) ∈ Set.range (P.y j)

private def sign (j : Fin t) (v : Fin n) : ℤˣ :=
  if h : used (P := P) j v then h.choose else 1

private def site (j : Fin t) : Set (Fin D.V) :=
  Set.range (D.vertex j) ∪ D.e '' {v | used (P := P) j v}

private def mark (j : Fin t) (k : Fin D.V) : ℤˣ :=
  Sum.elim (sign (P := P) j) (fun _ ↦ 1) (D.col.symm k)

private theorem mark_new (j : Fin t) (v : Fin (D.L j).n) :
    D.mark j (D.vertex j v) = 1 := by
  change Sum.elim (sign (P := P) j) (fun _ ↦ 1) (D.col.symm (D.col (.inr ⟨j,v⟩))) = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem mark_old (j : Fin t) (v : Fin n) :
    D.mark j (D.e v) = sign (P := P) j v := by
  change Sum.elim (sign (P := P) j) (fun _ ↦ 1) (D.col.symm (D.col (.inl v))) = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem atEnd (j : Fin t) (v : Fin n) (h : D.e v ∈ D.site j) :
    some (v,D.mark j (D.e v)) ∈ Set.range (P.y j) := by
  rcases h with ⟨w,eq⟩|⟨w,hw,eq⟩
  · exact (D.separate _ _ _ eq).elim
  obtain rfl := D.e.injective eq
  have use : used (P := P) j w := hw
  rw [mark_old,sign,dite_eq_left use]
  exact use.choose_spec

private theorem uniqueSite (x : Fin D.V) (outside : x ∉ Set.range D.e)
    (i j : Fin t) (hi : x ∈ D.site i) (hj : x ∈ D.site j) : i = j := by
  rcases hi with ⟨v,eq⟩|⟨v,_,eq⟩
  · rcases hj with ⟨w,eq'⟩|⟨w,_,eq'⟩
    · have h : (⟨i,v⟩ : (j : Fin t) × Fin (D.L j).n) = ⟨j,w⟩ :=
        Sum.inr.inj (D.col.injective (eq.trans eq'.symm))
      exact congrArg Sigma.fst h
    exact (outside ⟨w,eq'⟩).elim
  exact (outside ⟨v,eq⟩).elim

private theorem oldSupport {i : Fin m} {a : ℤˣ} {x : Fin D.V}
    (h : D.pad (P.bounds.A i) x = a) : ∃ v, D.e v = x ∧ P.bounds.A i v = a := by
  obtain ⟨v,rfl⟩ := D.col.surjective x
  rcases v with v|⟨j,v⟩
  · exact ⟨v,rfl,(D.pad_old _ v).symm.trans h⟩
  exact (a.ne_zero (h.symm.trans (D.pad_new _ _ _))).elim

private theorem matchSites {x y : Fin D.V} {a b : ℤˣ} (j : Fin t)
    (v : Fin (D.L j).n) (w : Fin D.V) (s : ℤˣ) (ne : D.vertex j v ≠ w)
    (hw : w ∈ D.site j) (hs : D.mark j w = s) (xy : x ≠ y)
    (hx : (signedUnit (D.vertex j v) 1 - signedUnit w s) x = a)
    (hy : (signedUnit (D.vertex j v) 1 - signedUnit w s) y = b) :
    x ∈ D.site j ∧ y ∈ D.site j ∧ -(a*b) = D.mark j x * D.mark j y := by
  have left : D.vertex j v ∈ D.site j := Or.inl ⟨v,rfl⟩
  have ends (z : Fin D.V) (c : ℤˣ)
      (h : (signedUnit (D.vertex j v) 1 - signedUnit w s) z = c) :
      z = D.vertex j v ∧ c = 1 ∨ z = w ∧ c = -s := by
    by_cases e : z = D.vertex j v
    · subst z
      exact Or.inl ⟨rfl,Units.ext (by simpa [signedUnit,ne] using h.symm)⟩
    by_cases f : z = w
    · subst z
      exact Or.inr ⟨rfl,Units.ext (by simpa [signedUnit,e] using h.symm)⟩
    exact (c.ne_zero (by simpa [signedUnit,e,f] using h.symm)).elim
  rcases ends x a hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ends y b hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | contradiction | simp [left,hw,hs,mark_new]

private theorem origin {x y : Fin D.V} {a b : ℤˣ} (r : D.Rows) (lt : x < y)
    (hx : D.coeff r x = a) (hy : D.coeff r y = b) :
    (∃ h v w, D.e v = x ∧ D.e w = y ∧ (linkGraph P.bounds.A P.y).Joins h v w ∧
      (linkGraph P.bounds.A P.y).σ h = -(a*b)) ∨
    ∃ j, x ∈ D.site j ∧ y ∈ D.site j ∧ -(a*b) = D.mark j x * D.mark j y := by
  rcases r with i | (⟨j,k⟩ | (⟨j,i⟩ | ⟨⟨j,k⟩,i⟩))
  · obtain ⟨v,rfl,ev⟩ := D.oldSupport (i := i) hx
    obtain ⟨w,rfl,ew⟩ := D.oldSupport (i := i) hy
    have valid : IsLink P.bounds.A P.y ⟨.inl i,v,w,a,b⟩ := ⟨lt,ev,ew⟩
    exact Or.inl ⟨⟨_,valid⟩,v,w,rfl,rfl,Or.inl ⟨rfl,rfl⟩,rfl⟩
  · refine Or.inr ⟨j,D.matchSites j _ _ 1 ((D.vertex j).injective.ne
      ((D.valid j).2.1 k).symm) (.inl ⟨_,rfl⟩) (D.mark_new _ _) lt.ne hx hy⟩
  · change D.joinRow j i x = _ at hx
    change D.joinRow j i y = _ at hy
    unfold joinRow at hx hy
    cases e : P.y j (i-1) with
    | none =>
      have ends (z : Fin D.V) (c : ℤˣ) (h : signedUnit (D.term j i) 1 z = c) :
          z = D.term j i := by
        by_contra bad
        exact c.ne_zero (by simpa [signedUnit,bad] using h.symm)
      simp only [e,placed,sub_zero] at hx hy
      exact (lt.ne ((ends x a hx).trans (ends y b hy).symm)).elim
    | some z =>
      obtain ⟨v,s⟩ := z
      rw [e] at hx hy
      have mem : D.e v ∈ D.site j := Or.inr ⟨v,⟨s,i-1,e⟩,rfl⟩
      obtain ⟨k,hk⟩ := D.atEnd j v mem
      exact Or.inr ⟨j,D.matchSites j _ _ s (D.separate _ _ _) mem
        (P.consistent j k (i-1) v _ _ hk e) lt.ne hx hy⟩
  exact Or.inr ⟨j,D.matchSites j _ _ 1 ((D.vertex j).injective.ne
    ((D.L j).terminal.injective.ne (show i ≠ i+1 by fin_cases i <;> decide)))
    (.inl ⟨_,rfl⟩) (D.mark_new _ _) lt.ne hx hy⟩

private theorem links (a) (x y : Fin D.V) (h : (linkGraph D.R.A Fin.elim0).Joins a x y) :
    (∃ b v w, D.e v = x ∧ D.e w = y ∧ (linkGraph P.bounds.A P.y).Joins b v w ∧
      (linkGraph P.bounds.A P.y).σ b = (linkGraph D.R.A Fin.elim0).σ a) ∨
    ∃ j, x ∈ D.site j ∧ y ∈ D.site j ∧
      (linkGraph D.R.A Fin.elim0).σ a = D.mark j x * D.mark j y := by
  rcases a with ⟨⟨i,u,v,p,s⟩,lt,mem⟩
  rcases i with i|i
  · change D.R.A i u = p ∧ D.R.A i v = s at mem
    have e := D.origin (a := p) (b := s) (D.row.symm i) lt mem.1 mem.2
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    rcases e with ⟨b,j,k,a,c,d,f⟩|⟨j,a,c,d⟩
    · exact Or.inl ⟨b,k,j,c,a,Or.symm d,f⟩
    exact Or.inr ⟨j,c,a,d.trans (mul_comm ..)⟩
  exact i.elim0

private def assemble
    {d : (j : Fin t) → Fin (P.C j).size → Fin (P.C j).size}
    {p : (j : Fin t) → Triple → Fin (P.C j).size}
    (which : potentialsWithTablesStrong_aux_choice P d D.S D.z p) : potentialsWithTablesStrong_aux_system P d where
  S := D.S
  z := D.z
  N := D.V
  M := D.numRows
  R := D.R
  c := D.cost
  e := D.e
  pick := p
  fee := D.fee
  bill := D.bill
  which := which
  expansion := D.expansion
  sites := ⟨D.site,D.mark,D.uniqueSite,D.atEnd,D.links⟩
  old := fun x hx ↦ ((D.spec x).mp hx).1
  ranges := fun j ↦ ⟨D.lo j,D.hi j,D.box j,D.ranges j⟩
  anchored := D.anchor
  widths := D.widths
  read := D.read
  traceEq := D.read_eq

section Encoding

variable {Ω : Type} {E : Env Ω} {t' : Ω → ℕ} {s : ∀ u, Fin (t' u) → ℕ}

private theorem potentialsWithTablesStrong_aux_next_slot {i : Ω → Fin 3} (h : SP E fun u ↦ .idx (i u).val) :
    SP E fun u ↦ .idx (i u + 1).val := by
  refine ((h.eq (Run.const E 2)).iteIdx (Run.zero E) (h.add (Run.one E))).congr fun u ↦ ?_
  generalize i u = j
  fin_cases j <;> rfl

private theorem potentialsWithTablesStrong_aux_prev_slot {i : Ω → Fin 3} (h : SP E fun u ↦ .idx (i u).val) :
    SP E fun u ↦ .idx (i u - 1).val := by
  refine (potentialsWithTablesStrong_aux_next_slot (potentialsWithTablesStrong_aux_next_slot h)).congr fun u ↦ ?_
  generalize i u = j
  fin_cases j <;> rfl

variable {n' m' : Ω → ℕ} {A : ∀ u, Potentials (n' u) (m' u) (t' u)}
  {U : ∀ u, potentialsWithTablesStrong_aux_install (A u)}

private theorem Data.potentialsWithTablesStrong_aux_pull (h : Data E U) {Ω' : Type} {F : Env Ω'} {π : Ω' → Ω}
    (l : Lift F E π) : Data F (fun u ↦ U (π u)) :=
  ⟨h.input.pull l,h.nets.pull l,h.chosen.pull l,h.pos.pull l⟩

private theorem Data.potentialsWithTablesStrong_aux_node (h : Data E U) {j : ∀ u, Fin (t' u)} {v : ∀ u, Fin ((U u).L (j u)).n}
    (idx : SP E fun u ↦ .idx (j u).val) (hv : SP E fun u ↦ .idx (v u).val) :
    SP E fun u ↦ .idx ((U u).vertex (j u) (v u)).val :=
  h.input.snd.fst.fst.len.add (potentialsWithTablesStrong_aux_flatIndex h.potentialsWithTablesStrong_aux_vertices (j := j) (k := v) idx hv)

private theorem Data.potentialsWithTablesStrong_aux_terminal (h : Data E U) {j : ∀ u, Fin (t' u)} {i : Ω → Fin 3}
    (idx : SP E fun u ↦ .idx (j u).val) (hi : SP E fun u ↦ .idx (i u).val) :
    SP E fun u ↦ .idx ((U u).term (j u) (i u)).val :=
  h.potentialsWithTablesStrong_aux_node (j := j) (v := fun u ↦ ((U u).L (j u)).terminal (i u)) idx
    ((h.nets.get idx).snd.fst.get hi)

private theorem potentialsWithTablesStrong_aux_pos {v : ∀ u, Fin (n' u)}
    (dim : SP E fun u ↦ .idx (n' u)) (idx : SP E fun u ↦ .idx (v u).val) :
    SP E fun u ↦ .integerVector (signedUnit (v u) 1) :=
  potentialsWithTablesStrong_aux_unit dim idx ((Run.no E).congr fun _ ↦ by simp)

private theorem potentialsWithTablesStrong_aux_pad (h : Data E U)
    {x : ∀ u, Fin (n' u) → ℤ} (hx : SP E fun u ↦ .integerVector (x u)) :
    SP E fun u ↦ .integerVector ((U u).pad (x u)) := by
  refine optimizationWithoutLabel_aux_both (a := fun _ ↦ Equiv.refl _)
    (b := fun u ↦ finSigmaFinEquiv (n := fun j ↦ ((U u).L j).n))
    (f := fun u k ↦ .rat ((Sum.elim (x u) (fun _ ↦ (0 : ℤ)) k : ℤ) : ℚ)) hx ?_
  refine h.potentialsWithTablesStrong_aux_vertices.sumIdxArray.vec fun F _ _ ↦ ?_
  exact (Run.zeroQ F).congr fun _ ↦ by simp

variable {j : ∀ u, Fin (t' u)} {i : Ω → Fin 3}

private theorem potentialsWithTablesStrong_aux_place (h : Data E U)
    (idx : SP E fun u ↦ .idx (j u).val) (hi : SP E fun u ↦ .idx (i u).val) :
    SP E fun u ↦ .integerVector ((U u).placed ((A u).y (j u) (i u))) :=
  potentialsWithTablesStrong_aux_pin h (((h.input.snd.snd.get idx).fst).get hi)

private theorem potentialsWithTablesStrong_aux_join (h : Data E U)
    (idx : SP E fun u ↦ .idx (j u).val) (hi : SP E fun u ↦ .idx (i u).val) :
    SP E fun u ↦ .integerVector ((U u).joinRow (j u) (i u)) :=
  potentialsWithTablesStrong_aux_subtract
    (potentialsWithTablesStrong_aux_pos h.potentialsWithTablesStrong_aux_dimension (h.potentialsWithTablesStrong_aux_terminal idx hi))
    (potentialsWithTablesStrong_aux_place h idx (potentialsWithTablesStrong_aux_prev_slot hi))

private theorem potentialsWithTablesStrong_aux_gap (h : Data E U)
    (idx : SP E fun u ↦ .idx (j u).val) (hi : SP E fun u ↦ .idx (i u).val) :
    SP E fun u ↦ .integerVector ((U u).traceRow (j u) (i u)) :=
  potentialsWithTablesStrong_aux_subtract
    (potentialsWithTablesStrong_aux_pos h.potentialsWithTablesStrong_aux_dimension (h.potentialsWithTablesStrong_aux_terminal idx hi))
    (potentialsWithTablesStrong_aux_pos h.potentialsWithTablesStrong_aux_dimension (h.potentialsWithTablesStrong_aux_terminal idx (potentialsWithTablesStrong_aux_next_slot hi)))

private theorem potentialsWithTablesStrong_aux_arc (h : Data E U)
    {a : ∀ u, Fin ((U u).L (j u)).m}
    (idx : SP E fun u ↦ .idx (j u).val) (arc : SP E fun u ↦ .idx (a u).val) :
    SP E fun u ↦ .integerVector ((U u).arcRow (j u) (a u)) := by
  have ends := (h.nets.get idx).snd.snd.fst.get arc
  exact potentialsWithTablesStrong_aux_subtract
    (potentialsWithTablesStrong_aux_pos h.potentialsWithTablesStrong_aux_dimension (h.potentialsWithTablesStrong_aux_node (j := j)
      (v := fun u ↦ ((U u).L (j u)).D.head (a u)) idx ends.snd))
    (potentialsWithTablesStrong_aux_pos h.potentialsWithTablesStrong_aux_dimension (h.potentialsWithTablesStrong_aux_node (j := j)
      (v := fun u ↦ ((U u).L (j u)).D.tail (a u)) idx ends.fst))

/-- Find a coordinate extremum by comparing table entries pairwise. -/
private theorem potentialsWithTablesStrong_aux_extreme {b : Ω → ℤ}
    {x : ∀ u, Fin (n' u) → ℤ} (data : SP E fun u ↦ .integerVector (x u))
    (bound : ∀ u k, b u ≤ x u k) (attain : ∀ u, ∃ k, x u k = b u) :
    SP E fun u ↦ .rat (b u) := by
  let R := fun u k ↦ ∀ l, x u k ≤ x u l
  have existsKey (u) : ∃ k, R u k := by
    obtain ⟨k,e⟩ := attain u
    exact ⟨k,fun l ↦ e.trans_le (bound u l)⟩
  have best : SP E fun u ↦ .idx (pick (existsKey u)).val := by
    refine data.len.selectIndex (R := R) existsKey fun F l k ↦ ?_
    have y := data.pull l
    have val := y.get (i := Sigma.snd) k
    refine y.len.all (R := fun u j ↦ x u.1 u.2 ≤ x u.1 j) fun H r j ↦ ?_
    exact ((val.pull r).leQ ((y.pull r).get (i := Sigma.snd) j)).iff fun _ ↦ Int.cast_le
  refine (data.get (i := fun u ↦ pick (existsKey u)) best).congr fun u ↦ ?_
  obtain ⟨k,e⟩ := attain u
  exact congrArg (fun z : ℤ ↦ Value.rat z)
    (le_antisymm ((pick_spec (existsKey u) k).trans_eq e) (bound u _))

private theorem potentialsWithTablesStrong_aux_edges (h : Data E U)
    (idx : SP E fun u ↦ .idx (j u).val) (hi : SP E fun u ↦ .idx (i u).val) :
    (SP E fun u ↦ .rat ((U u).edge (U u).lo (j u) (i u))) ∧
      SP E fun u ↦ .rat ((U u).edge (U u).hi (j u) (i u)) := by
  let C := fun u ↦ (A u).C (j u)
  let x := fun u k ↦ ((C u).entry k).q (i u)
  have data := (h.input.snd.snd.get idx).snd
  have vals : SP E fun u ↦ .integerVector (x u) := by
    refine data.len.vec fun F l k ↦ ?_
    exact ((data.pull l).get (i := Sigma.snd) k).fst.get (hi.pull l)
  have fixed := vals.get (i := fun u ↦ (U u).z.2 (j u)) (h.pos.get idx)
  have inside (u k) := ((U u).box (j u) ((C u).entry k).q).mp
    (mem_image_of_mem _ (mem_univ k))
  have low : SP E fun u ↦ .rat ((U u).lo (j u) (i u)) := by
    refine potentialsWithTablesStrong_aux_extreme vals (fun u k ↦ (inside u k).2.1 _) ?_
    intro u
    obtain ⟨ξ,mem,eq⟩ := (U u).minAt (j u) (i u)
    obtain ⟨k,_,rfl⟩ := mem_image.mp mem
    exact ⟨k,eq⟩
  have high : SP E fun u ↦ .rat (-((U u).hi (j u) (i u))) := by
    refine potentialsWithTablesStrong_aux_extreme (negProgram vals)
      (fun u k ↦ neg_le_neg ((inside u k).2.2 _)) ?_
    intro u
    obtain ⟨ξ,mem,eq⟩ := (U u).maxAt (j u) (i u)
    obtain ⟨k,_,rfl⟩ := mem_image.mp mem
    exact ⟨k,congrArg Neg.neg eq⟩
  have test := h.chosen.mem idx
  constructor
  · refine (test.iteQ fixed low).congr fun u ↦ ?_
    simp [edge,fix,x,C]
  refine (test.iteQ fixed high.negQ).congr fun u ↦ ?_
  simp [edge,fix,x,C]

private def potentialsWithTablesStrong_aux_record (x : Fin n → ℤ) (b : ℤ) (l : Option ℤ) : Value :=
  .pair (.integerVector x) (.pair (.rat b) (match l with
    | none => .pair (.bit false) (.bit false)
    | some z => .pair (.bit true) (.rat z)))

private def potentialsWithTablesStrong_aux_line (r : D.Rows) : Value :=
  potentialsWithTablesStrong_aux_record (D.coeff r) (D.upper r) (D.lower r)

private theorem potentialsWithTablesStrong_aux_interval
    {x : ∀ u, Fin (n' u) → ℤ} {a b : Ω → ℤ}
    (hx : SP E fun u ↦ .integerVector (x u))
    (ha : SP E fun u ↦ .rat (a u)) (hb : SP E fun u ↦ .rat (b u)) :
    SP E fun u ↦ potentialsWithTablesStrong_aux_record (x u) (b u) (some (a u)) :=
  hx.both (hb.both ((Run.yes E).both ha))

private theorem potentialsWithTablesStrong_aux_arcs (h : Data E U) :
    SP E fun u ↦ .indices (fun j ↦ ((U u).L j).m) := by
  refine h.nets.len.vec fun F l j ↦ ?_
  exact ((h.nets.pull l).get (i := Sigma.snd) j).snd.snd.fst.len

private theorem potentialsWithTablesStrong_aux_sizes (h : Data E U) :
    SP E fun u ↦ .indices (fun j ↦ ((A u).C j).size) := by
  refine h.nets.len.vec fun F l j ↦ ?_
  exact ((h.input.snd.snd.pull l).get (i := Sigma.snd) j).snd.len

/-- Concatenate the original rows, the network arcs, the terminal equations,
and the trace intervals in the order used by the replacement system. -/
private theorem potentialsWithTablesStrong_aux_rows (h : Data E U) :
    SP E fun u ↦ optimizationWithoutLabel_aux_arr (U u).row
      (potentialsWithTablesStrong_aux_line (U u)) := by
  let L := fun u ↦ potentialsWithTablesStrong_aux_line (U u)
  let arc := fun u ↦ finSigmaFinEquiv (n := fun j ↦ ((U u).L j).m)
  let pos := fun u ↦ finSigmaFinEquiv (n := fun j ↦ ((A u).C j).size)
  let join := fun u ↦ @finProdFinEquiv (t' u) 3
  let tr := fun u ↦ (Equiv.prodCongr (pos u) (Equiv.refl (Fin 3))).trans finProdFinEquiv
  have zero : SP E fun _ ↦ .rat ((0 : ℤ) : ℚ) := (Run.zeroQ E).congr fun _ ↦ by simp
  refine optimizationWithoutLabel_aux_both (a := fun u ↦ Equiv.refl (Fin (m' u)))
    (b := fun u ↦ arc u ⊞ₒ join u ⊞ₒ tr u) (f := L) ?_ ?_
  · refine h.input.fst.fst.len.vec fun F l a ↦ ?_
    have input := h.input.fst.pull l
    have row := input.fst.get (i := Sigma.snd) a
    exact (potentialsWithTablesStrong_aux_pad (h.potentialsWithTablesStrong_aux_pull l)
      (x := fun i ↦ (A i.1).bounds.A i.2) row).both
        ((input.snd.fst.get (i := Sigma.snd) a).both ((Run.no F).both (Run.no F)))
  refine optimizationWithoutLabel_aux_both (a := arc) (b := fun u ↦ join u ⊞ₒ tr u)
    (f := fun u k ↦ L u (.inr k)) ?_ ?_
  · have size := potentialsWithTablesStrong_aux_arcs h
    refine size.sumIdxArray.vec fun F l a ↦ ?_
    obtain ⟨j,k⟩ := potentialsWithTablesStrong_aux_unflatten (size.pull l) (i := Sigma.snd) a
    have bounds := ((h.nets.pull l).get j).snd.snd.snd.snd
    exact potentialsWithTablesStrong_aux_interval
      (potentialsWithTablesStrong_aux_arc (h.potentialsWithTablesStrong_aux_pull l) j k)
      (bounds.fst.get k) (bounds.snd.get k)
  refine optimizationWithoutLabel_aux_both (a := join) (b := tr)
    (f := fun u k ↦ L u (.inr (.inr k))) ?_ ?_
  · refine optimizationWithoutLabel_aux_grid
      (f := fun u k ↦ L u (.inr (.inr (.inl k)))) h.nets.len (Run.const E 3) ?_
    intro F l j i
    exact potentialsWithTablesStrong_aux_interval
      (potentialsWithTablesStrong_aux_join (h.potentialsWithTablesStrong_aux_pull l) j i) (zero.pull l) (zero.pull l)
  have sizes := potentialsWithTablesStrong_aux_sizes h
  refine optimizationWithoutLabel_aux_grid
    (f := fun u k ↦ L u (.inr (.inr (.inr ((pos u).symm k.1,k.2)))))
    sizes.sumIdxArray (Run.const E 3) ?_
  intro F l a i
  have j := (potentialsWithTablesStrong_aux_unflatten (sizes.pull l) (i := fun v ↦ (finProdFinEquiv.symm v.2).1) a).1
  obtain ⟨low,high⟩ := potentialsWithTablesStrong_aux_edges (h.potentialsWithTablesStrong_aux_pull l) j i
  exact potentialsWithTablesStrong_aux_interval
    (potentialsWithTablesStrong_aux_gap (h.potentialsWithTablesStrong_aux_pull l) j i) low high

private theorem potentialsWithTablesStrong_aux_readings (h : Data E U) :
    SP E fun u ↦ (U u).R.systemInput := by
  have rows := potentialsWithTablesStrong_aux_rows h
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · exact rows.len.vec fun _ l i ↦ ((rows.pull l).get (i := Sigma.snd) i).fst
  · exact rows.len.vec fun _ l i ↦ ((rows.pull l).get (i := Sigma.snd) i).snd.fst
  exact rows.len.vec fun _ l i ↦ ((rows.pull l).get (i := Sigma.snd) i).snd.snd

private theorem potentialsWithTablesStrong_aux_sumInt {x : ∀ u, Fin (n' u) → ℤ}
    (size : SP E fun u ↦ .idx (n' u))
    (body : ∀ F : Env (Steps n'), Lift F E Sigma.fst → SP F (fun i ↦ .idx i.2.val) →
      SP F (fun i ↦ .rat (x i.1 i.2))) :
    SP E fun u ↦ .rat ((∑ k, x u k : ℤ) : ℚ) :=
  (size.sumQ (x := fun u k ↦ (x u k : ℚ)) body).congr fun _ ↦ by simp

private theorem potentialsWithTablesStrong_aux_tolls (h : Data E U)
    {v : ∀ u, Fin (U u).V} (idx : SP E fun u ↦ .idx (j u).val)
    (hv : SP E fun u ↦ .idx (v u).val) :
    SP E fun u ↦ .rat ((U u).toll (j u) (v u)) := by
  let x := fun u (b : Fin ((U u).L (j u)).m) ↦
    ((U u).L (j u)).cost b * (U u).arcRow (j u) b (v u)
  have costs := (h.nets.get idx).snd.snd.snd.fst
  have total : SP E fun u ↦ .rat ((∑ b, x u b : ℤ) : ℚ) := by
    refine potentialsWithTablesStrong_aux_sumInt (x := x) costs.len fun F l b ↦ ?_
    have row := potentialsWithTablesStrong_aux_arc (E := F) (h.potentialsWithTablesStrong_aux_pull l) (j := fun u ↦ j u.1)
      (a := Sigma.snd) (idx.pull l) b
    exact (((costs.pull l).get (i := Sigma.snd) b).mulQ
      (row.get (i := fun u ↦ v u.1) (hv.pull l))).congr fun _ ↦ by simp [x]
  refine ((h.chosen.mem idx).iteQ (Run.zeroQ E) total).congr fun u ↦ ?_
  by_cases hj : j u ∈ (U u).S <;> simp [toll,hj,x]

private theorem potentialsWithTablesStrong_aux_objective (h : Data E U) :
    SP E fun u ↦ .integerVector (U u).cost := by
  have base := potentialsWithTablesStrong_aux_pad h (clearProgram h.input.snd.fst)
  have scale := factors h.input.snd.fst
  refine h.potentialsWithTablesStrong_aux_dimension.vec fun F l v ↦ ?_
  have sum := potentialsWithTablesStrong_aux_sumInt (E := F) (x := fun u k ↦ (U u.1).toll k u.2)
    (h.nets.len.pull l) (fun H r j ↦ potentialsWithTablesStrong_aux_tolls (E := H)
      (h.potentialsWithTablesStrong_aux_pull (r.trans l)) (j := Sigma.snd) (v := fun u ↦ u.1.2) j (v.pull r))
  refine (((base.pull l).get (i := Sigma.snd) v).addQ
    ((scale.pull l).mulQ sum)).negQ.congr fun u ↦ ?_
  simp [cost]

private theorem potentialsWithTablesStrong_aux_isDefault {C : TraceTable ℕ} {k a : Fin C.size}
    (mem : a ∈ potentialsWithTablesStrong_aux_kept C)
    (eq : (C.entry a).q = (C.entry k).q) :
    k ∈ potentialsWithTablesStrong_aux_kept C ↔ a = k := by
  refine ⟨fun h ↦ ?_,fun e ↦ e ▸ mem⟩
  exact congrArg Subtype.val ((potentialsWithTablesStrong_aux_equiv C).injective
    (a₁ := ⟨a,mem⟩) (a₂ := ⟨k,h⟩) (Subtype.ext eq))

private theorem potentialsWithTablesStrong_aux_lookup (h : Data E U)
    {d : ∀ u, (j : Fin (t' u)) → Fin ((A u).C j).size → Fin ((A u).C j).size}
    {p : ∀ u, (j : Fin (t' u)) → Triple → Fin ((A u).C j).size}
    (hd : ∀ u, potentialsWithTables_aux_default (A u) (d u))
    (kept : ∀ u j i, d u j i ∈ potentialsWithTablesStrong_aux_kept ((A u).C j))
    (which : ∀ u, potentialsWithTablesStrong_aux_choice (A u) (d u) (U u).S (U u).z (p u))
    (idx : SP E fun u ↦ .idx (j u).val) :
    SP E fun u ↦ .vec ((A u).C (j u)).size fun k ↦
      .pair (.integerVector (((A u).C (j u)).entry k).q)
        (.bit (decide (p u (j u) (((A u).C (j u)).entry k).q = k))) := by
  let C := fun u ↦ (A u).C (j u)
  have data : SP E fun u ↦ potentialsWithTablesStrong_aux_entries (C u) :=
    (h.input.snd.snd.get idx).snd
  have mask := potentialsWithTablesStrong_aux_mask data
  have pos := h.pos.get idx
  refine data.len.vec fun F l k ↦ ?_
  refine ((data.pull l).get (i := Sigma.snd) k).fst.both (Q := fun _ _ ↦ True) ?_
  have prescribed := (pos.pull l).eqFin (E := F) (i := fun u ↦ (U u.1).z.2 (j u.1)) (j := Sigma.snd) k
  refine (((h.chosen.mem idx).pull l).ite prescribed
    ((mask.pull l).get (i := Sigma.snd) k)).congr fun i ↦ ?_
  rcases i with ⟨u,k⟩
  by_cases hj : j u ∈ (U u).S
  · simp only [hj,↓reduceIte,(which u (j u)).1 hj]
  simp only [C,hj,↓reduceIte,(which u (j u)).2 hj,
    potentialsWithTablesStrong_aux_isDefault (kept u (j u) k) (hd u (j u) k).1]

private theorem potentialsWithTablesStrong_aux_keys (h : Data E U)
    {d : ∀ u, (j : Fin (t' u)) → Fin ((A u).C j).size → Fin ((A u).C j).size}
    {p : ∀ u, (j : Fin (t' u)) → Triple → Fin ((A u).C j).size}
    (hd : ∀ u, potentialsWithTables_aux_default (A u) (d u))
    (kept : ∀ u j i, d u j i ∈ potentialsWithTablesStrong_aux_kept ((A u).C j))
    (which : ∀ u, potentialsWithTablesStrong_aux_choice (A u) (d u) (U u).S (U u).z (p u)) :
    SP E fun u ↦ potentialsWithTablesStrong_aux_key ((U u).assemble (which u)) := by
  have embed : SP E fun u ↦ .indices (fun v ↦ ((U u).e v).val) :=
    h.input.snd.fst.fst.len.vec fun _ _ index ↦ index
  refine embed.both (Q := fun _ _ ↦ True) (h.nets.len.vec fun F l j ↦ ?_)
  have entries := potentialsWithTablesStrong_aux_lookup (E := F) (h.potentialsWithTablesStrong_aux_pull l)
    (d := fun u ↦ d u.1) (p := fun u ↦ p u.1) (j := Sigma.snd)
    (fun u ↦ hd u.1) (fun u ↦ kept u.1) (fun u ↦ which u.1) j
  refine Run.both (P := fun _ _ ↦ True) ?_ entries
  refine (Run.const F 3).vec fun H r i ↦ ?_
  have placed := fun (k : Steps (fun _ : Steps t' ↦ 3) → Fin 3)
      (hk : SP H fun u ↦ .idx (k u).val) ↦
    potentialsWithTablesStrong_aux_place (E := H) (h.potentialsWithTablesStrong_aux_pull (r.trans l)) (j := fun u ↦ u.1.2)
      (i := k) (j.pull r) hk
  exact potentialsWithTablesStrong_aux_subtract
    (placed (fun u ↦ u.2-1) (potentialsWithTablesStrong_aux_prev_slot i)) (placed Sigma.snd i)

end Encoding

/-- Extract the tension component of each representation. Fix the options
whose position is specified by the branch and use defaults elsewhere. -/
private theorem potentialsWithTablesStrong_aux_construct (q : ℕ) :
    potentialsWithTablesStrong_aux_build q := by
  intro Ω I d hd kept nonempty net valid a legal
  choose ξ f N M hM exactCost output using valid
  choose low high box width minimum maximum using fun u j ↦
    potentialsWithTables_aux_width ((I u).P.C j) ((I u).tables j) (nonempty u j)
  have positive (u j) : 0 < ((I u).P.C j).size := by
    obtain ⟨x,hx⟩ := nonempty u j
    obtain ⟨k,_,_⟩ := mem_image.mp hx
    exact Fin.pos k
  let z := fun u j ↦ (⟨a u j - 1,by have := positive u j; have := legal u j; omega⟩ :
    Fin ((I u).P.C j).size)
  let S := fun u ↦ univ.filter fun j ↦ 0 < a u j
  let U : ∀ u, potentialsWithTablesStrong_aux_install (I u).P := fun u ↦
    ⟨M u,f u,hM u,exactCost u,low u,high u,box u,width u,minimum u,maximum u,S u,(0,z u)⟩
  choose p which using fun u ↦ potentialsWithTablesStrong_aux_select (hd u) (U u).S (U u).z
  have marked (u j) : j ∈ (U u).S ↔ 0 < a u j := by simp [U,S]
  refine ⟨fun u ↦ (U u).assemble (which u),marked,?_,?_⟩
  · intro u j hj
    exact Nat.sub_add_cancel ((marked u j).mp hj)
  intro E input nets positions
  have data : Data E U := by
    refine ⟨input,?_,?_,?_⟩
    · refine nets.len.vec fun F l j ↦ ?_
      have row := (nets.pull l).get (i := Sigma.snd) j
      have repr := row.congr (fun i ↦ output i.1 i.2)
      exact repr.snd.snd
    · refine positions.len.mask fun F l j ↦ ?_
      exact ((Run.zero F).lt ((positions.pull l).get (i := Sigma.snd) j)).iff fun i ↦
        (marked i.1 i.2).symm
    refine positions.len.vec fun F l j ↦ ?_
    exact ((positions.pull l).get (i := Sigma.snd) j).sub (Run.one F)
  exact ⟨potentialsWithTablesStrong_aux_keys data hd kept which,
    (potentialsWithTablesStrong_aux_readings data).both (potentialsWithTablesStrong_aux_objective data)⟩

end potentialsWithTablesStrong_aux_install
end Driver
end potentialsWithTables_aux_data
open potentialsWithTables_aux_data

/-- Theorem 16.1 with the register bound used in Appendix Q.9. For each fixed arity,
the trace widths in the reduction to Theorem 15.4 have polynomial sum. -/
theorem potentialsWithTablesStrong (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (program : Program) (d e : ℕ), ∀ {n m t : ℕ} (P : Potentials n m t),
      P.Bounded → ComponentPacking (linkGraph P.bounds.A P.y) q → (∀ j, OptionTable (P.C j)) →
      StrongRun program d e (n + m + t + ∑ j, (P.C j).size) P.systemInput fun out ↦
        ∃ xs, out = .ofList P.output xs ∧ (∀ z ∈ xs, P.Feasible z) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : P.Solution → G, P.labels ν ψ →
              ListsMaxima xs P.Feasible (fun z ↦ -P.price z) ψ := by
  obtain ⟨b,few⟩ := potentialsWithTables_aux_few hg hν
  suffices reduced :
      ∃ (program : Program) (d e : ℕ), ∀ {n m t : ℕ} (P : Potentials n m t),
        P.Bounded → ComponentPacking (linkGraph P.bounds.A P.y) q → (∀ j, OptionTable (P.C j)) →
        StrongRun program d e (n + m + t + ∑ j, (P.C j).size) P.systemInput fun out ↦
          ∃ xs, out = .ofList P.output xs ∧ (∀ z ∈ xs, P.Feasible z) ∧
            ∃ D, potentialsWithTables_aux_default P D ∧
              ∀ z, P.Feasible z → (potentialsWithTables_aux_exceptions P D z).card ≤ b →
                potentialsWithTables_aux_branch P g ν xs z by
    obtain ⟨program,d,e,run⟩ := reduced
    refine ⟨program,d,e,?_⟩
    intro n m t P bounded packed tables
    obtain ⟨cost,out,exec,calls,time,bits,xs,eq,valid,D,hD,lists⟩ := run P bounded packed tables
    refine ⟨cost,out,exec,calls,time,bits,xs,eq,valid,?_⟩
    intro G _ _ order ψ label r attainable
    obtain ⟨z,hz,rz⟩ := attainable
    obtain ⟨y,hy,ry,_,size⟩ := few P D hD order ψ label z hz
    obtain ⟨w,hw,rw',_⟩ := potentialsWithTables_aux_restore P xs y (lists y hy size) order label
    let F := xs.toFinset.filter fun x ↦ ψ x = r
    have ne : F.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,rw'.trans (ry.trans rz)⟩⟩
    obtain ⟨v,hv,best⟩ := F.exists_min_image P.price ne
    obtain ⟨member,rv⟩ := Finset.mem_filter.mp hv
    refine ⟨v,List.mem_toFinset.mp member,rv,?_⟩
    intro z hz rz
    obtain ⟨u,hu,ru,le,small⟩ := few P D hD order ψ label z hz
    obtain ⟨x,hx,rx,cheap⟩ := potentialsWithTables_aux_restore P xs u (lists u hu small) order label
    have xf : x ∈ F := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,rx.trans (ru.trans rz)⟩
    exact neg_le_neg ((best x xf).trans (cheap.trans le))
  suffices sol : ∃ (program : Program) (d e : ℕ),
      ∀ i : potentialsWithTablesStrong_aux_problem q,
        StrongRun program d e (potentialsWithTablesStrong_aux_size i) i.P.systemInput
          (potentialsWithTablesStrong_aux_post i.P b g ν) by
    obtain ⟨program,d,e,run⟩ := sol
    exact ⟨program,d,e,fun P bounded packed tables ↦ run ⟨_,_,_,P,bounded,packed,tables⟩⟩
  exact potentialsWithTablesStrong_aux_drive b hg hν
    (potentialsWithTablesStrong_aux_install.potentialsWithTablesStrong_aux_construct q)

end GroupOptimization.DeltaModularIP.StableBox
end

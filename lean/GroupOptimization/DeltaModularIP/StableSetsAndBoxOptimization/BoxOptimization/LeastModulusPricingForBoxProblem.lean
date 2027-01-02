import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.IntersectionsAndSums
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusPricingForBoxProblem.Instance

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)
open leastModulusForAffinePricing_aux_data

namespace leastModulusPricingForBoxProblem_aux_data

open Finset

namespace leastModulusPricingForBoxProblem_aux_estimates

open GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program
open Shared splittingInTheoremC_aux_data

variable {D : ℕ}

namespace Sparse

open Interface

private def children : Value → List Value
  | .pair (.idx 2) (.pair x y) => [x,y]
  | .pair (.idx 3) (.vec _ v) => List.ofFn v
  | _ => []

private def emit : Value → List Value
  | .pair (.idx 1) x => [x]
  | _ => []

private def mass (q : List Value) := (q.map Value.words).sum

private def safe (q : List Value) (b : ℕ) := ∀ x ∈ q, x.width ≤ b

private theorem good {x : Value} {A : Set Value} (r : Records x A) :
    mass (children x) + mass (emit x) < x.words ∧
      safe (children x) x.width ∧ safe (emit x) x.width := by
  cases r with
  | @vector n v A h =>
    simp only [children,emit,mass,List.map_ofFn,List.sum_ofFn,List.map_nil,List.sum_nil,
      Function.comp_def,Nat.add_zero,Value.words,Value.width]
    refine ⟨by omega,?_,by simp [safe]⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    apply le_trans _ (le_max_right ..)
    exact Finset.le_sup (f := fun j ↦ (v j).width) (mem_univ i)
  | _ => simp [children,emit,mass,safe,Value.words,Value.width] <;> omega

private def valid (q : List Value) := ∀ x ∈ q, ∃ A, Records x A

private def contents (q : List Value) (z : Value) :=
  ∃ x ∈ q, ∃ A, Records x A ∧ z ∈ A

private theorem unique {x : Value} {A B : Set Value} (r : Records x A) (s : Records x B) :
    A = B := by
  induction r generalizing B with
  | empty => cases s; rfl
  | single => cases s; rfl
  | append _ _ ih jh =>
    cases s with
    | append a b => rw [ih a,jh b]
  | vector _ ih =>
    cases s with
    | vector h => exact congrArg (fun f ↦ ⋃ i, f i) (funext fun i ↦ ih i (h i))

private theorem expand {x : Value} {A : Set Value} (h : Records x A) (z : Value) :
    valid (children x) ∧ (z ∈ A ↔ z ∈ emit x ∨ contents (children x) z) := by
  have only {v : Value} {S : Set Value} (t : Records v S) :
      (∃ U, Records v U ∧ z ∈ U) ↔ z ∈ S :=
    ⟨fun ⟨_,r,hz⟩ ↦ unique r t ▸ hz,fun hz ↦ ⟨_,t,hz⟩⟩
  cases h with
  | empty => simp [valid,children,emit,contents]
  | single => simp [valid,children,emit,contents]
  | append a b =>
    simp only [valid,children,List.mem_cons,List.not_mem_nil,or_false,emit,contents,false_or,
      Set.mem_union]
    constructor
    · rintro _ (rfl|rfl)
      · exact ⟨_,a⟩
      · exact ⟨_,b⟩
    constructor
    · rintro (l|r)
      · exact ⟨_,.inl rfl,_,a,l⟩
      · exact ⟨_,.inr rfl,_,b,r⟩
    · rintro ⟨_,(rfl|rfl),p⟩
      · exact .inl ((only a).mp p)
      · exact .inr ((only b).mp p)
  | vector h =>
    simp only [children,valid,contents,emit,List.not_mem_nil,false_or,Set.mem_iUnion]
    constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨_,h i⟩
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,_,h i,hi⟩
    rintro ⟨x,hx,p⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨i,(only (h i)).mp p⟩

private structure Scan where
  q : List Value
  acc : List Value

private def Scan.next : Scan → Scan
  | ⟨[],acc⟩ => ⟨[],acc⟩
  | ⟨x::q,acc⟩ => ⟨children x ++ q,emit x ++ acc⟩

private def Scan.val (s : Scan) := Value.pair (.list id s.q) (.list id s.acc)

private def scan (x : Value) : ℕ → Scan
  | 0 => ⟨[x],[]⟩
  | i+1 => (scan x i).next

private structure Inv (x : Value) (A : Set Value) (i : ℕ) (s : Scan) : Prop where
  ok : valid s.q
  mem : ∀ z, z ∈ A ↔ z ∈ s.acc ∨ contents s.q z
  width : safe s.q x.width ∧ safe s.acc x.width
  size : mass s.q + mass s.acc ≤ x.words
  drops : s.q ≠ [] → i + mass s.q ≤ x.words

private theorem advance {x : Value} {A : Set Value} {i : ℕ} (s : Scan) (inv : Inv x A i s) :
    Inv x A (i+1) s.next := by
  obtain ⟨q,r⟩ := s
  cases q with
  | nil => exact ⟨inv.ok,inv.mem,inv.width,inv.size,fun h ↦ (h rfl).elim⟩
  | cons a l =>
    obtain ⟨B,ha⟩ := inv.ok a (List.mem_cons_self ..)
    obtain ⟨small,left,right⟩ := good ha
    have cap := inv.width.1 a (List.mem_cons_self ..)
    refine ⟨?_,?_,⟨?_,?_⟩,?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact (expand ha u).1 u h
      · exact inv.ok u (List.mem_cons_of_mem _ h)
    · intro z
      rw [inv.mem]
      have rem : contents (a :: l) z ↔ z ∈ B ∨ contents l z := by
        constructor
        · rintro ⟨u,hu,C,hc,hz⟩
          rcases List.mem_cons.mp hu with rfl|h
          · exact .inl (unique hc ha ▸ hz)
          · exact .inr ⟨_,h,_,hc,hz⟩
        rintro (h|⟨u,hu,C,hc,hz⟩)
        · exact ⟨_,List.mem_cons_self ..,_,ha,h⟩
        exact ⟨_,List.mem_cons_of_mem _ hu,_,hc,hz⟩
      have app : contents (children a ++ l) z ↔ contents (children a) z ∨ contents l z := by
        unfold contents
        simp only [List.mem_append,or_and_right,exists_or]
      simp only [Scan.next,List.mem_append,rem,app,(expand ha z).2]
      tauto
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact (left u h).trans cap
      exact inv.width.1 u (List.mem_cons_of_mem _ h)
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact (right u h).trans cap
      exact inv.width.2 u h
    · have h := inv.size
      simp only [Scan.next,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        at small h ⊢
      omega
    · intro _
      have h := inv.drops (by simp)
      simp only [Scan.next,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        at small h ⊢
      omega

private theorem invariant {x : Value} {A : Set Value} (h : Records x A) (i : ℕ) :
    Inv x A i (scan x i) := by
  induction i with
  | succ i ih => exact advance _ ih
  | zero =>
    refine ⟨?_,?_,by simp [scan,safe],by simp [scan,mass],by simp [scan,mass]⟩
    · simpa [scan,valid] using (show ∃ B, Records x B from ⟨_,h⟩)
    intro z
    simp only [scan,List.not_mem_nil,false_or,contents,List.mem_singleton,exists_eq_left]
    exact ⟨fun hz ↦ ⟨_,h,hz⟩,fun ⟨_,k,hz⟩ ↦ unique k h ▸ hz⟩

private theorem positive (x : Value) : 0 < x.words := by
  cases x <;> simp [Value.words]

private theorem length (v : List Value) : v.length ≤ mass v := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have := positive a
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem words (v : List Value) : (Value.list id v).words ≤ 2 * mass v + 1 := by
  have h : (∑ i : Fin v.length, (v.get i).words) = mass v := by
    rw [← List.sum_ofFn,← Function.comp_def (f := Value.words) (g := v.get),← List.map_ofFn,
      List.ofFn_get]
    rfl
  simp only [Value.list,Value.words,id_eq,h]
  have := length v
  omega

private theorem finished {x : Value} {A : Set Value} (h : Records x A) {i : ℕ} (hi : x.words ≤ i) :
    ∀ z, z ∈ A ↔ z ∈ (scan x i).acc := by
  have inv := invariant h i
  have empty : (scan x i).q = [] := by
    by_contra hn
    have := inv.drops hn
    have := length (scan x i).q
    have := List.length_pos_iff.mpr hn
    omega
  intro z
  simp [inv.mem z,empty,contents]

variable {Ω : Type 1} {E : Env Ω}

private theorem view {x : Value} (h : ∃ A, Records x A) :
    ∃ (k : ℕ) (v : Value), x = .pair (.idx k) v ∧
      (k = 2 → ∃ a b, v = .pair a b ∧ children x = [a,b]) ∧
      (k = 3 → v = .list id (children x)) ∧
      (k ≠ 2 → k ≠ 3 → children x = []) ∧
      emit x = if k = 1 then [v] else [] := by
  obtain ⟨A,h⟩ := h
  cases h with
  | @vector n v A _ =>
    refine ⟨3,_,rfl,by simp,fun _ ↦ ?_,by simp,rfl⟩
    change Value.vec n v = Value.list id (List.ofFn v)
    exact Value.vec_eq (List.length_ofFn).symm fun i j eq ↦ by
      simp [List.get_eq_getElem,← eq]
  | empty => exact ⟨0,_,rfl,by simp,by simp,by simp [children],rfl⟩
  | single x => exact ⟨1,_,rfl,by simp,by simp,by simp [children],rfl⟩
  | @append x y _ _ _ _ =>
    exact ⟨2,_,rfl,fun _ ↦ ⟨x,y,rfl,rfl⟩,by simp,by simp,rfl⟩

private theorem singleton {x : Ω → Value} (h : SP E x) :
    SP E (fun i ↦ .list id [x i]) :=
  h.singleton (e := fun _ ↦ id) (a := x)

private theorem nil (E : Env Ω) : SP E (fun _ ↦ .list id ([] : List Value)) :=
  Run.nil E (fun _ ↦ id)

private theorem read {x : Ω → Value} (h : SP E x) (ok : ∀ i, ∃ A, Records (x i) A) :
    SP E (fun i ↦ .list id (children (x i))) ∧ SP E (fun i ↦ .list id (emit (x i))) := by
  choose k v eq pair vec rest out using fun i ↦ view (ok i)
  have arg := h.congr eq
  constructor
  · refine (arg.fst.eq (Run.const E 2)).branchOn ?_ ?_
    · intro D r
      choose a b hp he using fun (i : {i // k i = 2}) ↦ pair i.val i.property
      have item := (arg.snd.pull r).congr hp
      exact ((singleton item.fst).append (singleton item.snd)).congr fun i ↦ by rw [he]; rfl
    intro D r
    refine ((arg.fst.pull r).eq (Run.const D 3)).branchOn ?_ ?_
    · intro _ s
      exact (arg.snd.pull (s.trans r)).congr fun i ↦ vec i.1.1 i.2
    intro F _
    exact (nil F).congr fun i ↦ by rw [rest i.1.1 i.1.2 i.2]
  exact ((arg.fst.eq (Run.one E)).ite (singleton arg.snd) (nil E)).congr fun i ↦ by
    rw [out]; split <;> rfl

private theorem uncons {x : Ω → Value} {l : Ω → List Value}
    (h : SP E (fun i ↦ .list id (x i :: l i))) :
    SP E x ∧ SP E (fun i ↦ .list id (l i)) := by
  constructor
  · exact h.listGet (i := fun _ ↦ ⟨0,Nat.succ_pos _⟩) (Run.zero E)
  have len : SP E (fun i ↦ .idx (l i).length) := (h.len.sub (Run.one E)).congr fun _ ↦ by simp
  exact len.vec fun D r j ↦
    (h.pull r).listGet (i := fun i ↦ i.2.succ) (j.add (Run.one D))

private theorem step {s : Ω → Scan} (h : SP E (fun i ↦ (s i).val))
    (inv : ∀ i, valid (s i).q) : SP E (fun i ↦ (s i).next.val) := by
  let C := fun i ↦ (s i).q = []
  have test : SP E (fun i ↦ .bit (decide (C i))) := (h.fst.len.eq (Run.zero E)).iff
    fun _ ↦ List.length_eq_zero_iff
  refine test.branchOn ?_ ?_
  · intro D r
    exact (h.pull r).congr fun i ↦ by
      have e : (s i.1).q = [] := i.2
      change (s i.1).val = (Scan.next ⟨(s i.1).q,(s i.1).acc⟩).val
      simp [Scan.val,e,Scan.next]
  intro D r
  choose a l eq using fun (i : {i // ¬ C i}) ↦ List.exists_cons_of_ne_nil i.2
  obtain ⟨head,tail⟩ := uncons (x := a) (l := l)
    ((h.fst.pull r).congr fun i ↦ by rw [eq])
  obtain ⟨left,right⟩ := read head fun i ↦ inv i.1 _ (by rw [eq]; simp)
  refine ((left.append tail).both (right.append (h.snd.pull r))).congr fun i ↦ ?_
  change _ = (Scan.next ⟨(s i.1).q,(s i.1).acc⟩).val
  rw [eq]
  rfl

/-- Read one batch from the pending list per step. Emitted records are
preserved with multiplicities, but subsequent searches need only membership. -/
private theorem flatten {x : Ω → Value} {A : Ω → Set Value}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (size : Fast E (fun i ↦ .idx (E.N i)))
    (h : Fast E x) (ok : ∀ i, Records (x i) (A i)) :
    ∃ l : Ω → List Value, Fast E (fun i ↦ .list id (l i)) ∧
      ∀ i z, z ∈ A i ↔ z ∈ l i := by
  obtain ⟨d,hd⟩ := h.fit.1.bound
  let n := fun i ↦ (E.N i + 2)^d
  let s := fun i k ↦ (scan (x i) k).val
  refine ⟨fun i ↦ (scan (x i) (n i)).acc,?_,fun i ↦ finished (ok i) (hd i)⟩
  refine Fast.sp unit (size.pair h) fun D input ↦ ?_
  refine input.snd.share fun F r val width ↦ ?_
  have count : SP F (fun i ↦ .idx (n i)) :=
    ((input.fst.pull r).add (Run.const F 2)).powIdx d
  have bound : Storage F n s (fun _ _ _ ↦ True) := by
    constructor
    · refine (((Small.const 2).mul val.words).add (.const 3) |>.pull Sigma.fst).mono fun i ↦ ?_
      have a := (invariant (ok i.1) i.2.val).size
      have b := words (scan (x i.1) i.2.val).q
      have c := words (scan (x i.1) i.2.val).acc
      simp only [s,Scan.val,Value.words]
      omega
    · refine ((width.pull Sigma.fst).restrict (fun _ _ h ↦ h.1)).mono fun i ↦ ?_
      obtain ⟨q,a⟩ := (invariant (ok i.1) i.2.val).width
      exact max_le (Value.list_width q) (Value.list_width a)
  have init : SP F (fun i ↦ s i 0) := (singleton val).both (nil F)
  exact (count.fold init bound (fun _ _ _ state ↦
    step (Ω := Steps n) (s := fun i ↦ scan (x i.1) i.2.val) state
      (fun i ↦ (invariant (ok i.1) i.2.val).ok))).snd

/-- Pick any copy of a keyed record, returning the default if the key
does not occur. Distinct copies of one key always carry the same data. -/
private theorem lookup {n : Ω → ℕ} {keys : ∀ i, Fin (n i) → Value}
    {v : ∀ i, Fin (n i) → Value} {x d : Ω → Value}
    {P : ∀ i, Fin (n i) → Prop} [∀ i, DecidablePred (P i)]
    (rows : SP E (fun i ↦ .vec (n i) fun j ↦ .pair (keys i j) (v i j)))
    (hits : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (P i j))))
    (default : SP E d) (yes : ∀ i j, P i j → v i j = x i)
    (no : ∀ i, (¬ ∃ j, P i j) → d i = x i) : SP E x := by
  let C := fun i ↦ ∃ j, P i j
  have found : SP E (fun i ↦ .bit (decide (C i))) :=
    hits.len.any (R := P) fun _ r j ↦ (hits.pull r).get (i := fun i ↦ i.2) j
  refine found.branchOn ?_ ?_
  · intro D r
    have ex := fun (i : Subtype C) ↦ i.property
    have pick := (hits.len.pull r).selectIndex (R := fun i ↦ P i.1) ex
      fun _ s j ↦ (hits.pull (s.trans r)).get (i := fun i ↦ i.2) j
    exact ((rows.pull r).get pick).snd.congr fun i ↦
      yes _ _ (GroupSFM.Machine.pick_spec (ex i))
  intro _ r
  exact (default.pull r).congr fun i ↦ no _ i.2

private theorem matrix {m n : Ω → ℕ} {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {l : Ω → List Value} (hm : SP E fun i ↦ .idx (m i)) (hn : SP E fun i ↦ .idx (n i))
    (rows : SP E (fun i ↦ .list id (l i))) (mem : ∀ i z, z ∈ matrixRecords (A i) ↔ z ∈ l i) :
    SP E (fun i ↦ .integerMatrix (A i)) := by
  choose x y ne eq using fun i (j : Fin (l i).length) ↦
    show ∃ a b, A i a b ≠ 0 ∧ (l i).get j =
      .pair (.pair (.idx a.val) (.idx b.val)) (.rat (A i a b)) from
      (mem i _).mpr ((l i).get_mem j)
  have table := rows.congr fun i ↦ congrArg (Value.vec _) (funext (eq i))
  refine hm.vec fun D r a ↦ (hn.pull r).vec fun F s b ↦ ?_
  let P := fun (i : Steps (fun i : Steps m ↦ n i.1)) j ↦
    x i.1.1 j = i.1.2 ∧ y i.1.1 j = i.2
  have hits : SP F (fun i ↦ .vec (l i.1.1).length fun j ↦ .bit (decide (P i j))) := by
    refine (rows.len.pull (s.trans r)).vec fun _ u j ↦ ?_
    have item := (table.pull (u.trans (s.trans r))).get (i := fun i ↦ i.2) j
    exact (item.fst.fst.eqFin (a.pull (u.trans s))).conj (item.fst.snd.eqFin (b.pull u))
  refine lookup (P := P) (table.pull (s.trans r)) hits (Run.zeroQ F) ?_ ?_
  · rintro i j ⟨ha,hb⟩
    rw [ha,hb]
  intro i h
  have hz : A i.1.1 i.1.2 i.2 = 0 := by
    by_contra nz
    have elem := (mem i.1.1 _).mp ⟨i.1.2,i.2,nz,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp elem
    have e := (eq i.1.1 j).symm.trans hj
    simp only [Value.pair.injEq,Value.idx.injEq] at e
    exact h ⟨j,Fin.ext e.1.1,Fin.ext e.1.2⟩
  simp [hz]

private theorem coords {n r : Ω → ℕ} {f : ∀ i, Fin (n i) ↪ Fin (r i)}
    {l : Ω → List Value} (hn : SP E (fun i ↦ .idx (n i)))
    (rows : SP E (fun i ↦ .list id (l i)))
    (mem : ∀ i z, z ∈ Set.range (fun j ↦ Value.pair (.idx j.val) (.idx (f i j).val)) ↔
      z ∈ l i) : SP E (fun i ↦ .vec (n i) fun j ↦ .idx (f i j).val) := by
  choose a eq using fun i (j : Fin (l i).length) ↦
    show ∃ b, Value.pair (.idx b.val) (.idx (f i b).val) = (l i).get j from
      (mem i _).mpr ((l i).get_mem j)
  have table := rows.congr fun i ↦ congrArg (Value.vec _) (funext fun j ↦ (eq i j).symm)
  refine hn.vec fun D r j ↦ ?_
  let P := fun i : Steps n ↦ fun k ↦ a i.1 k = i.2
  have hits : SP D (fun i ↦ .vec (l i.1).length fun k ↦ .bit (decide (P i k))) := by
    refine (rows.len.pull r).vec fun _ s k ↦ ?_
    exact ((table.pull (s.trans r)).get (i := fun i ↦ i.2) k).fst.eqFin (j.pull s)
  refine lookup (P := P) (table.pull r) hits (Run.zero D) ?_ ?_
  · intro i k e
    rw [show a i.1 k = i.2 from e]
  intro i h
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((mem i.1 _).mp (Set.mem_range_self i.2))
  have e := (eq i.1 k).trans hk
  exact (h ⟨k,Fin.ext (Value.idx.inj (Value.pair.inj e).1)⟩).elim

private theorem parts {n m : Ω → ℕ} {p : ∀ i, Fin (m i) → Finset (Fin (n i))}
    {l : Ω → List Value} (hm : SP E (fun i ↦ .idx (m i))) (hn : SP E (fun i ↦ .idx (n i)))
    (rows : SP E (fun i ↦ .list id (l i)))
    (mem : ∀ i z, (∃ j k, k ∈ p i j ∧ z = Value.pair (.idx j.val) (.idx k.val)) ↔ z ∈ l i) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .mask (p i j)) := by
  choose x y hx eq using fun i (j : Fin (l i).length) ↦ (mem i _).mpr ((l i).get_mem j)
  have table := rows.congr fun i ↦ congrArg (Value.vec _) (funext (eq i))
  refine hm.vec fun D r a ↦ (hn.pull r).mask fun F s b ↦ ?_
  refine ((rows.len.pull (s.trans r)).any
    (R := fun i j ↦ x i.1.1 j = i.1.2 ∧ y i.1.1 j = i.2) ?_).iff fun i ↦ ?_
  · intro _ u j
    have item := (table.pull (u.trans (s.trans r))).get (i := fun i ↦ i.2) j
    exact (item.fst.eqFin (a.pull (u.trans s))).conj (item.snd.eqFin (b.pull u))
  constructor
  · rintro ⟨j,h,g⟩
    rw [← h,← g]
    exact hx _ _
  intro h
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((mem i.1.1 _).mp ⟨_,_,h,rfl⟩)
  have e := Value.pair.inj ((eq i.1.1 j).symm.trans hj)
  exact ⟨j,Fin.ext (Value.idx.inj e.1),Fin.ext (Value.idx.inj e.2)⟩

private def signs {n} (S : TUBlocks n) : Matrix (Fin S.t) (Fin S.v) ℤ :=
  Matrix.of fun j k ↦ match (S.Λ j).sign k with
    | none => 0
    | some ε => (ε : ℤ)

private theorem signMem {n} (S : TUBlocks n) (z : Value) :
    z ∈ matrixRecords (signs S) ↔ ∃ i u ε, (S.Λ i).sign u = some ε ∧
      z = .pair (.pair (.idx i.val) (.idx u.val)) (.rat (ε : ℤ)) := by
  constructor
  · rintro ⟨i,u,ne,rfl⟩
    cases h : (S.Λ i).sign u with
    | none => simp [signs,h] at ne
    | some a => exact ⟨i,u,a,h,by simp [signs,h]⟩
  rintro ⟨i,u,a,h,rfl⟩
  exact ⟨i,u,by simp [signs,h],by simp [signs,h]⟩

private theorem terminals {n : Ω → ℕ} {S : ∀ i, TUBlocks (n i)}
    (sys : ∀ i, (S i).System) (h : SP E (fun i ↦ .integerMatrix (signs (S i)))) :
    SP E (fun i ↦ .vec (S i).t fun j ↦ ((S i).Λ j).input) := by
  refine h.len.vec fun D r j ↦ ?_
  have row := (h.pull r).get (i := fun i ↦ i.2) j
  have g : SP D (fun i ↦ .bit (((S i.1).Λ i.2).grounded)) :=
    (Run.yes D).congr fun i ↦ congrArg Value.bit ((sys i.1).2.2.1 i.2).symm
  refine g.both (row.len.vec fun F s u ↦ ?_)
  have x := (row.pull s).entry u
  have a := (x.eqQ (Run.zeroQ F)).neg
  have b := x.eqQ ((Run.zeroQ F).subQ (Run.oneQ F))
  refine (a.both b).congr fun i ↦ ?_
  cases e : ((S i.1.1).Λ i.1.2).sign i.2 with
  | none => simp [signs,e]
  | some ε =>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signs,e]
    norm_num

private def dense {m n : ℕ} (S : TUBlocks n) (f : Fin n ↪ Fin m) :=
  Value.pair (.vec n fun j ↦ .idx (f j).val) S.input

private theorem decode {m n : Ω → ℕ} {S : ∀ i, TUBlocks (n i)}
    {f : ∀ i, Fin (n i) ↪ Fin (m i)} {v : Ω → Value}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (size : Fast E (fun i ↦ .idx (E.N i)))
    (arg : Fast E v) (sys : ∀ i, (S i).System)
    (out : ∀ i, SystemOutput (S i) (f i) (v i)) :
    Fast E (fun i ↦ dense (S i) (f i)) := by
  choose c a b p t eq hc ha hb hp ht using out
  have input := arg.congr eq
  have h := input.snd
  obtain ⟨lc,vc,mc⟩ := flatten unit size h.fst hc
  obtain ⟨la,va,ma⟩ := flatten unit size h.snd.fst ha
  obtain ⟨lb,vb,mb⟩ := flatten unit size h.snd.snd.fst hb
  obtain ⟨lp,vp,mp⟩ := flatten unit size h.snd.snd.snd.fst hp
  obtain ⟨lt,vt,mt⟩ := flatten unit size h.snd.snd.snd.snd ht
  have cols := Fast.sp unit (input.fst.fst.pair vc) fun _ z ↦
    coords (f := f) z.fst z.snd mc
  have rows := Fast.sp unit (input.fst.pair va) fun _ z ↦
    matrix (A := fun i ↦ (S i).M) z.fst.snd.fst z.fst.fst z.snd ma
  have vertices := Fast.sp unit (input.fst.pair vb) fun _ z ↦
    matrix (A := fun i ↦ (S i).P) z.fst.snd.snd.fst z.fst.fst z.snd mb
  have part := Fast.sp unit (input.fst.pair vp) fun _ z ↦
    parts (p := fun i ↦ (S i).part) z.fst.snd.snd.snd z.fst.fst z.snd mp
  have lists := Fast.sp unit (input.fst.pair vt) fun _ z ↦ terminals sys
    (matrix (A := fun i ↦ signs (S i)) z.fst.snd.snd.snd z.fst.snd.snd.fst z.snd
      (fun i x ↦ (signMem _ _).trans (mt i x)))
  refine cols.pair (input.fst.fst.pair (rows.pair (vertices.pair ?_)))
  exact Fast.sp unit (part.pair lists) fun _ z ↦ z.fst.len.vec fun _ r l ↦
    ((z.fst.pull r).get (i := fun i ↦ i.2) l).both
      ((z.snd.pull r).get (i := fun i ↦ i.2) l)

end Sparse

namespace Sections

open Submodule

/-- Embed a single factor with zero on the other side. -/
private def push (e : Fin m ↪ Fin n) : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x := Function.extend e x 0
  map_add' x y := by
    ext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp [e.injective.extend_apply]
    simp [Function.extend,h]
  map_smul' a x := by
    ext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp [e.injective.extend_apply]
    simp [Function.extend,h]

private theorem atCoord (e : Fin m ↪ Fin n) (x : Fin m → ℚ) (i) : push e x (e i) = x i :=
  e.injective.extend_apply x 0 i

private theorem outside (e : Fin m ↪ Fin n) (x : Fin m → ℚ) (i) (h : i ∉ Set.range e) :
    push e x i = 0 := by
  change Function.extend e x (0 : Fin n → ℚ) i = 0
  simp [Function.extend,show ¬∃ j, e j = i from h]

private theorem minor (L : RationalSpace (Fin n)) (e : Fin m ↪ Fin n) :
    CoordinateMinor L (L.comap (push e)) := by
  let S := Set.range e
  let f : Fin m ↪ ↥(Sᶜᶜ) := ⟨fun i ↦ ⟨e i,by simp [S]⟩,
    fun i j h ↦ e.injective (congrArg Subtype.val h)⟩
  refine ⟨Sᶜ,f,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨y,⟨hy,zero⟩,rfl⟩,rfl⟩
    have eq : push e (fun i ↦ y (e i)) = y := by
      ext i
      by_cases hi : i ∈ S
      · obtain ⟨j,rfl⟩ := hi
        exact atCoord ..
      rw [outside e _ i hi]
      have g : read ℚ (Subtype.val : ↥(Sᶜᶜᶜ) → Fin n) y = 0 := zero
      exact (congrFun g ⟨i,by simpa using hi⟩).symm
    exact show push e (fun i ↦ y (e i)) ∈ L from eq.symm ▸ hy
  intro h
  refine ⟨_,⟨push e x,⟨h,?_⟩,rfl⟩,funext fun i ↦ atCoord e x i⟩
  exact funext fun i ↦ outside e x i (by simpa [S] using i.2)

private theorem cap {h : ℕ} {L R : RationalSpace (Fin n)}
    (d : dist L R ≤ h^2) (hL : μ L ≤ D) (hR : μ R ≤ 2^h) (e : Fin m ↪ Fin n) :
    μ ((L ⊓ R).comap (push e)) ≤ 2^(2*h^2) * D * 2^h := by
  have le := (projectionsSectionsAndReduction.1 (L ⊓ R) ∅).2.2.1 _ (minor (L ⊓ R) e)
  obtain ⟨pos,bound⟩ := intersectionsAndSums L R
  refine le.trans ((le_max_left _ (μ (L ⊔ R))).trans
    ((Nat.le_mul_of_pos_left _ pos).trans (bound.trans ?_)))
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ hL) hR
  refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold dist at d
  omega

private theorem codim {L R : RationalSpace (Fin n)} {V : RationalSpace (Fin m)}
    (e : Fin m ↪ Fin n) (eq : V = R.comap (push e)) :
    finrank ℚ V - finrank ℚ ((L ⊓ R).comap (push e)) ≤ dist L R := by
  let J := push e
  have inj : Function.Injective J := by
    intro a b he
    ext i
    exact (atCoord e a i).symm.trans ((congrFun he (e i)).trans (atCoord e b i))
  have map (A : RationalSpace (Fin m)) : finrank ℚ (A.map J) = finrank ℚ A := by
    exact (Submodule.equivMapOfInjective J inj A).finrank_eq.symm
  have sub : V.map J ≤ R := map_le_iff_le_comap.mpr eq.le
  have cut : ((L ⊓ R).comap J).map J = V.map J ⊓ (L ⊓ R) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,eq.symm ▸ (show z ∈ R.comap J from hz.2),rfl⟩,hz⟩
    rintro ⟨⟨z,_,rfl⟩,hz⟩
    exact ⟨z,hz,rfl⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (V.map J) (L ⊓ R)
  have u := Submodule.finrank_mono (sup_le sub (inf_le_right : L ⊓ R ≤ R))
  rw [← cut,map,map] at h
  unfold dist
  change finrank ℚ V - finrank ℚ ((L ⊓ R).comap J) ≤ _
  omega

/-- The two sections are taken in the original coordinate orders. -/
private theorem factor {v : Bool → ℕ} {V : ∀ b, RationalSpace (Fin (v b))}
    (e : ∀ b, Fin (v b) ↪ Fin n)
    (sep : ∀ b c, b ≠ c → Disjoint (Set.range (e b)) (Set.range (e c)))
    (R : RationalSpace (Fin n))
    (direct : ∀ x, x ∈ R ↔ ∀ b, (fun j ↦ x (e b j)) ∈ V b)
    (b : Bool) : V b = R.comap (push (e b)) := by
  ext x
  rw [mem_comap,direct]
  constructor
  · intro hx c
    by_cases g : b = c
    · subst c
      simpa only [atCoord] using hx
    have zero : (fun j ↦ push (e b) x (e c j)) = 0 := funext fun j ↦
      outside _ _ _ (fun h ↦ Set.disjoint_left.mp (sep b c g) h (Set.mem_range_self j))
    rw [zero]
    exact zero_mem _
  intro h
  simpa only [atCoord] using h b

private theorem coord {v : Bool → ℕ} (e : ∀ b, Fin (v b) ↪ Fin n)
    (F : EdgeSum n) (cover : ∀ b, Set.range (e b) = Interface.coordinates F b) :
    Function.Bijective (fun z : Σ b, Fin (v b) ↦ e z.1 z.2) := by
  have key (b j) : F.useKernel (F.coord.symm (e b j)).1 = b :=
    show e b j ∈ Interface.coordinates F b from (cover b) ▸ Set.mem_range_self j
  constructor
  · rintro ⟨b,j⟩ ⟨c,k⟩ (h : e b j = e c k)
    have eq : b = c := by rw [← key b j,h,key]
    subst c
    exact congrArg (Sigma.mk b) ((e b).injective h)
  intro x
  let b := F.useKernel (F.coord.symm x).1
  have h : x ∈ Set.range (e b) := (cover b).symm ▸ (show x ∈ Interface.coordinates F b from rfl)
  obtain ⟨j,hj⟩ := h
  exact ⟨⟨b,j⟩,hj⟩

private theorem split {v : Bool → ℕ} (e : ∀ b, Fin (v b) ↪ Fin n)
    (bij : Function.Bijective (fun z : Σ b, Fin (v b) ↦ e z.1 z.2))
    (x : Fin n → ℚ) : x = ∑ b, push (e b) (fun j ↦ x (e b j)) := by
  ext i
  obtain ⟨⟨b,j⟩,rfl⟩ := bij.2 i
  rw [Finset.sum_apply,sum_eq_single b]
  · exact (atCoord (e b) (fun j ↦ x (e b j)) j).symm
  · intro c _ ne
    apply outside
    rintro ⟨k,hk⟩
    have eq : (⟨c,k⟩ : Σ b, Fin (v b)) = ⟨b,j⟩ := bij.1 hk
    exact ne (congrArg Sigma.fst eq)
  simp

private theorem subspace {v : Bool → ℕ} (e : ∀ b, Fin (v b) ↪ Fin n)
    (bij : Function.Bijective (fun z : Σ b, Fin (v b) ↦ e z.1 z.2))
    (U : RationalSpace (Fin n)) (x : Fin n → ℚ)
    (hx : ∀ b, (fun j ↦ x (e b j)) ∈ U.comap (push (e b))) : x ∈ U :=
  by
    have h : (∑ b, push (e b) (fun j ↦ x (e b j))) ∈ U := U.sum_mem fun i _ ↦ hx i
    rwa [← split e bij x] at h

private theorem pullback (Q : Matrix (Fin k) (Fin n) ℤ) (e : Fin m ↪ Fin n) :
    kernel (Q.submatrix id e) = (kernel Q).comap (push e) := by
  have eq (x : Fin m → ℚ) :
      overQ (Q.submatrix id e) *ᵥ x = overQ Q *ᵥ push e x := by
    ext i
    let f := fun j ↦ overQ Q i j * push e x j
    change _ = ∑ j, f j
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (f := f) (by
      intro j _ hj
      have out : j ∉ Set.range e := by simpa using hj
      simp [f,outside _ _ j out]), Finset.sum_image e.injective.injOn]
    change (∑ j, overQ Q i (e j) * x j) = _
    simp [f,atCoord]
  ext x
  exact (congrArg (· = 0) (eq x)).to_iff

private theorem stacked (T : Matrix (Fin k) (Fin n) ℤ) (Q : Matrix (Fin m) (Fin n) ℤ) :
    kernel (stack T Q) = kernel T ⊓ kernel Q := by
  ext x
  change (overQ (stack T Q) *ᵥ x = 0) ↔ overQ T *ᵥ x = 0 ∧ overQ Q *ᵥ x = 0
  have l (i : Fin k) : (overQ (stack T Q) *ᵥ x) (Fin.castAdd m i) = (overQ T *ᵥ x) i := by
    simp [mulVec,dotProduct,overQ]
  have r (i : Fin m) : (overQ (stack T Q) *ᵥ x) (Fin.natAdd k i) = (overQ Q *ᵥ x) i := by
    simp [mulVec,dotProduct,overQ]
  constructor
  · intro h
    exact ⟨funext fun i ↦ (l i).symm.trans (congrFun h _),
      funext fun i ↦ (r i).symm.trans (congrFun h _)⟩
  rintro ⟨a,b⟩
  ext i
  cases i using Fin.addCases with
  | left i => exact (l i).trans (congrFun a i)
  | right i => exact (r i).trans (congrFun b i)

end Sections

namespace Dual

variable {Ω : Type 1} {E : Env Ω} {n m k : Ω → ℕ}

variable {D g h q : ℕ}

/-- First form a small lattice basis for the equations of the whole factor. -/
private theorem original (hD : 1 ≤ D) (S : ∀ i, TUBlocks (n i)) (b : Ω → Bool)
    (hi : ∀ i, (S i).Independent) (low : ∀ i, μ ((S i).space (b i)) ≤ D)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (sys : Fast E (fun i ↦ (S i).input)) (bit : Fast E (fun i ↦ .bit (b i))) :
    ∃ (r : Ω → ℕ) (X : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ),
      Fast E (fun i ↦ .integerMatrix (X i)ᵀ) ∧
      ∀ i, LatticeBasis (X i) (dual ((S i).space (b i))) ∧
        EntriesAtMost (X i)ᵀ D ∧ kernel (X i)ᵀ = (S i).space (b i) := by
  let U := fun i ↦ dual ((S i).space (b i))
  have cap i : μ (U i) ≤ D := (latticeBasesAndDuality _).2.2.1.trans_le (low i)
  obtain ⟨a,t,Φ,Q,hΦ,_,ok⟩ := basisCode hD U (fun i ↦ dualRep (S i) (b i))
    (fun i ↦ dualRep_ok _ _ (hi i)) cap unit sys.fst (dualRep_code unit sys bit)
  let zero := fun i ↦ (0 : Matrix (Fin (n i)) (Fin 0) ℤ)
  have empty : Fast E (fun i ↦ .integerMatrix (zero i)) := by
    refine Fast.sp unit sys.fst fun _ a ↦ a.vec fun D _ _ ↦ ?_
    exact (Run.zero D).zeroHeights
  have basis0 (i) : IntegralBasis (zero i) ⊥ :=
    ⟨linearIndependent_empty_type, by rw [Set.range_eq_empty, Submodule.span_empty]⟩
  obtain ⟨X,hX,xb⟩ := extendCode hD (fun _ ↦ ⊥) U (fun _ ↦ bot_le)
    (fun i ↦ by rw [μ_eq_rho,Cap.rho_bot]; exact hD) cap basis0 (fun i ↦ (ok i).1) unit empty hΦ
  refine ⟨_,X,hX,fun i ↦ ?_⟩
  obtain ⟨base,size⟩ := (xb i).2.2 rfl
  exact ⟨base,fun j k ↦ (size k j).trans (cap i),
    (splittingInTheoremC_aux_minors (X i)ᵀ _ base (low i)).1⟩

private theorem restricted {a : Ω → ℕ} {Q : ∀ i, Matrix (Fin (a i)) (Fin (m i)) ℤ}
    {e : ∀ i, Fin (n i) ↪ Fin (m i)} (unit : Fast E (fun _ ↦ Seed.seed true))
    (mat : Fast E (fun i ↦ .integerMatrix (Q i)))
    (col : Fast E (fun i ↦ .vec (n i) fun j ↦ .idx (e i j).val)) :
    Fast E (fun i ↦ .integerMatrix ((Q i).submatrix id (e i))) := by
  refine Fast.sp unit (mat.pair col) fun _ z ↦ z.fst.len.vec fun _ r j ↦ ?_
  have row := (z.fst.pull r).get (i := fun i ↦ i.2) j
  refine (z.snd.len.pull r).vector fun _ t l ↦ ?_
  exact (row.pull t).entry (j := fun i : Steps (fun u : Steps a ↦ n u.1) ↦ e i.1.1 i.2)
    (((z.snd.pull r).pull t).get (i := fun i ↦ i.2) l)

/-- Compute the rows to be priced by extending the dual basis of a factor.
The old rows and the new ones together cut out its zero-extended section. -/
private theorem equations {a : Ω → ℕ} {b : Ω → Bool}
    {S : ∀ i, TUBlocks (n i)} {e : ∀ i, Fin (n i) ↪ Fin (m i)}
    {L R : ∀ i, RationalSpace (Fin (m i))} {Q : ∀ i, Matrix (Fin (a i)) (Fin (m i)) ℤ}
    (hD : 1 ≤ D) (K : ℕ) (hk : D + D*D ≤ K)
    (hi : ∀ i, (S i).Independent) (hp : ∀ i, (S i).linkGraph.PackingAtMost K)
    (low : ∀ i, μ ((S i).space (b i)) ≤ D)
    (high : ∀ i, μ ((L i ⊓ R i).comap (Sections.push (e i))) ≤ D)
    (close : ∀ i, dist (L i) (R i) ≤ D)
    (proj : ∀ i, (S i).space (b i) = (R i).comap (Sections.push (e i)))
    (ker : ∀ i, kernel (Q i) = L i)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (sys : Fast E (fun i ↦ (S i).input)) (bit : Fast E (fun i ↦ .bit (b i)))
    (mat : Fast E (fun i ↦ .integerMatrix (Q i)))
    (col : Fast E (fun i ↦ .vec (n i) fun j ↦ .idx (e i j).val)) :
    ∃ (r k : Ω → ℕ) (T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ)
      (F : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℤ),
      Fast E (fun i ↦ .integerMatrix (T i)) ∧ Fast E (fun i ↦ .integerMatrix (F i)) ∧
      ∀ i, k i ≤ D ∧ k i ≤ n i ∧ EntriesAtMost (T i) D ∧ EntriesAtMost (F i) K ∧
        leastModulusPricingForBoxProblem_aux_factor K (S i) (b i) (F i) ∧
        kernel (T i) = (S i).space (b i) ∧
        (S i).space (b i) ⊓ kernel (F i) = (L i ⊓ R i).comap (Sections.push (e i)) := by
  obtain ⟨r,X,hX,ok⟩ := original hD S b hi low unit sys bit
  let V := fun i ↦ (S i).space (b i)
  let Z := fun i ↦ (L i ⊓ R i).comap (Sections.push (e i))
  let A := fun i ↦ stack (X i)ᵀ ((Q i).submatrix id (e i))
  have ha : Fast E (fun i ↦ .integerMatrix (A i)) :=
    Fast.sp unit (hX.pair (restricted (e := e) unit mat col)) fun _ a ↦ stackProgram a.fst a.snd
  have sub (i) : Z i ≤ V i := by
    unfold V
    rw [proj]
    exact Submodule.comap_mono inf_le_right
  have desc (i) : (Presentation.equations (A i)).Describes (Z i) := by
    change kernel (A i) = _
    unfold A
    rw [Sections.stacked,(ok i).2.2,proj,Sections.pullback,ker,
      inf_comm]
    rfl
  have no := Fast.sp unit sys.fst fun D _ ↦ Run.no D
  have input := no.pair ((Fast.sp unit ha fun _ a ↦ a.len).pair ha)
  obtain ⟨l,_,B,_,hb,_,valid⟩ := basisCode hD Z (fun i ↦ .equations (A i)) desc high
    unit sys.fst input
  let U := fun i ↦ dual (V i)
  let W := fun i ↦ dual (Z i)
  have incl i : U i ≤ W i := Binary.dual_antitone (sub i)
  have u i : μ (U i) ≤ D := (latticeBasesAndDuality _).2.2.1.trans_le (low i)
  have w i : μ (W i) ≤ D := (latticeBasesAndDuality _).2.2.1.trans_le (high i)
  obtain ⟨s,_,Φ,_,hΦ,_,basisU⟩ := basisCode hD U (fun i ↦ dualRep (S i) (b i))
    (fun i ↦ dualRep_ok _ _ (hi i)) u unit sys.fst (dualRep_code unit sys bit)
  have dualDesc i : (Presentation.equations (B i)ᵀ).Describes (W i) := by
    change kernel (B i)ᵀ = dual (Z i)
    have eq : Cap.rowSpace (B i)ᵀ = Z i := ((integralBasis_iff _ _).mp (valid i).1).2
    rw [← eq]
    exact (Cap.dual_rowSpace _).symm
  have columns := countCols unit hb fun i ↦
    ((integralBasis_iff _ _).mp (valid i).1).dim.symm.trans_le (dim_le _)
  obtain ⟨t,_,Ψ,_,hΨ,_,basisW⟩ := basisCode hD W (fun i ↦ .equations (B i)ᵀ) dualDesc w
    unit sys.fst (no.pair (columns.pair (transpose unit hb columns)))
  obtain ⟨Y,hY,yb⟩ := extendCode hD U W incl u w (fun i ↦ (basisU i).1)
    (fun i ↦ (basisW i).1) unit hΦ hΨ
  refine ⟨_,_,fun i ↦ (X i)ᵀ,fun i ↦ (Y i)ᵀ,hX,hY,fun i ↦ ?_⟩
  have cod : finrank ℚ (V i) - finrank ℚ (Z i) ≤ D :=
    (Sections.codim (L := L i) (e i) (proj i)).trans (close i)
  have dim : finrank ℚ (W i) - finrank ℚ (U i) ≤ D := by
    have := Binary.finrank_add_finrank_dual (Z i)
    have := Binary.finrank_add_finrank_dual (V i)
    unfold W U
    rw [dual_eq,dual_eq]
    omega
  have sm : EntriesAtMost (Y i)ᵀ K := fun j l ↦ ((yb i).1 l j).trans
    ((Nat.add_le_add ((Nat.sub_le _ _).trans (u i)) (Nat.mul_le_mul dim (w i))).trans hk)
  obtain ⟨fact,eq,joint⟩ := extend (K := K) (S i) (b i) (Z i) (hi i) (hp i)
    (cod.trans (by omega)) (sub i) ((low i).trans (by omega)) ((high i).trans (by omega))
    (X i) (Y i) (ok i).1 (yb i)
  refine ⟨dim,(Nat.sub_le _ _).trans (dim_le (W i)),(ok i).2.1,sm,fact,eq,?_⟩
  change (S i).space (b i) ⊓ kernel (Y i)ᵀ = Z i
  rw [← eq,← joint]
  ext x
  change (overQ (X i)ᵀ *ᵥ x = 0 ∧ overQ (Y i)ᵀ *ᵥ x = 0) ↔
    overQ ((X i)ᵀ.fromRows (Y i)ᵀ) *ᵥ x = 0
  simp only [funext_iff,Sum.forall]
  rfl

end Dual

namespace Pairing

private theorem partPacking {v : Bool → ℕ} {S : ∀ b, TUBlocks (v b)} {h K : ℕ}
    (bound : (SignedGraph.disjointUnion fun b ↦ (S b).linkGraph).PackingAtMost h)
    (le : h ≤ K) (b : Bool) : (S b).linkGraph.PackingAtMost K := by
  have localBound : (S b).linkGraph.PackingAtMost h :=
    interface_aux_pack (G := (S b).linkGraph) bound
      (Function.Embedding.sigmaMk (β := fun c ↦ Fin (S c).v) b)
      (Function.Embedding.sigmaMk (β := fun c ↦ {l : (S c).Link // (S c).IsLink l}) b)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rintro ⟨c,bad,dis⟩
  let ι := Fin.castLE (Nat.succ_le_succ le)
  exact localBound ⟨c ∘ ι,fun i ↦ bad _,fun i j ne ↦
    dis (show ι i ≠ ι j from fun e ↦ ne (Fin.ext (congrArg (@Fin.val (K+1)) e)))⟩

private def keep (v : Bool → ℕ) := [false,true].filter (fun b ↦ decide (0 < v b))

private theorem present {v : Bool → ℕ} {b : Bool} : b ∈ keep v ↔ 0 < v b := by
  cases b <;> simp [keep]

private theorem unique (v : Bool → ℕ) : Function.Injective (keep v).get :=
  List.nodup_iff_injective_get.mp ((show [false,true].Nodup by simp).filter _)

private theorem dropEmpty {v r : Bool → ℕ} (h : ∀ b, 0 < r b → 0 < v b) :
    Function.Bijective (fun x : Σ i : Fin (keep v).length, Fin (r ((keep v).get i)) ↦
      (⟨(keep v).get x.1,x.2⟩ : Σ b, Fin (r b))) := by
  constructor
  · rintro ⟨i,j⟩ ⟨l,k⟩ eq
    have g : (keep v).get i = (keep v).get l := congrArg Sigma.fst eq
    obtain rfl := unique v g
    have e : j = k := by simpa using eq
    subst k; rfl
  rintro ⟨b,j⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (present.mpr (h b (lt_of_le_of_lt (Nat.zero_le _) j.isLt)))
  exact ⟨⟨i,j⟩,rfl⟩

private def blocks {v : Bool → ℕ} (e : ∀ b, Fin (v b) ↪ Fin n)
    (bij : Function.Bijective (fun z : Σ b, Fin (v b) ↦ e z.1 z.2))
    (S : ∀ b, TUBlocks (v b)) : EdgeSum n where
  count := (keep v).length
  size i := v ((keep v).get i)
  nonempty i := present.mp ((keep v).get_mem i)
  coord := Equiv.ofBijective _ (bij.comp (dropEmpty (v := v) (r := v) fun _ h ↦ h))
  system i := S ((keep v).get i)
  useKernel := (keep v).get

private theorem direct {v : Bool → ℕ} (e : ∀ b, Fin (v b) ↪ Fin n)
    (bij : Function.Bijective (fun z : Σ b, Fin (v b) ↦ e z.1 z.2))
    (S : ∀ b, TUBlocks (v b)) (R : RationalSpace (Fin n))
    (rep : ∀ x, x ∈ R ↔ ∀ b, (fun j ↦ x (e b j)) ∈ (S b).space b) :
    let F := blocks e bij S
    ∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (F.coord ⟨i,j⟩)) ∈ (F.system i).space (F.useKernel i) := by
  intro F x
  rw [rep]
  refine ⟨fun h i ↦ h ((keep v).get i),?_⟩
  intro h b
  by_cases pos : 0 < v b
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (present.mpr pos)
    exact h i
  have eq : (fun j ↦ x (e b j)) = 0 := funext fun j ↦ (pos (lt_of_le_of_lt (Nat.zero_le _) j.isLt)).elim
  rw [eq]; exact Submodule.zero_mem _

section

variable {Ω : Type 1} {E : Env Ω} {m : Ω → ℕ} {v : Ω → Bool → ℕ}
  {e : ∀ i b, Fin (v i b) ↪ Fin (m i)} {S : ∀ i b, TUBlocks (v i b)}

private theorem filter {a : Ω → Bool → Value}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (len : ∀ b, Fast E (fun i ↦ .idx (v i b)))
    (code : ∀ b, Fast E (fun i ↦ a i b)) :
    Fast E (fun i ↦ .list (a i) (keep (v i))) := by
  let L := fun i b ↦ if 0 < v i b then [b] else []
  have item (b) : Fast E (fun i ↦ .list (a i) (L i b)) := by
    refine Fast.sp unit ((len b).pair (code b)) fun D z ↦ ?_
    have one := z.snd.singleton (e := a) (a := fun _ ↦ b)
    refine (((Run.zero D).lt z.fst).ite one (Run.nil D a)).congr fun i ↦ ?_
    unfold L
    split <;> rfl
  refine Fast.sp unit ((item false).pair (item true)) fun _ z ↦
    (z.fst.append z.snd).congr fun i ↦ ?_
  by_cases l : 0 < v i false <;> by_cases r : 0 < v i true <;> simp [L,keep,l,r]

private theorem explicit
    (bij : ∀ i, Function.Bijective (fun z : Σ b, Fin (v i b) ↦ e i z.1 z.2))
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (src : ∀ b, Fast E (fun i ↦ Sparse.dense (S i b) (e i b))) :
    Fast E (fun i ↦ (blocks (e i) (bij i) (S i)).markedOutput) := by
  have len := fun b ↦ (src b).snd.fst
  refine Fast.pair (filter (a := fun i b ↦ (S i b).terminalMask) unit len ?_)
    (filter (a := fun i b ↦ .pair (.vec (v i b) fun j ↦ .idx (e i b j).val)
      (.pair (.bit b) (S i b).input)) unit len ?_)
  · intro b
    refine Fast.sp unit (src b).snd fun _ a ↦ ?_
    let z := a.snd.snd.snd
    refine z.len.vec fun D r j ↦ ?_
    have row := ((z.pull r).get (i := fun i ↦ i.2) j).snd.snd
    exact row.len.vec fun _ l k ↦ ((row.pull l).get (i := fun i ↦ i.2) k).fst
  intro b
  refine (src b).fst.pair (Fast.pair ?_ (src b).snd)
  cases b
  · exact Fast.sp unit unit fun D _ ↦ Run.no D
  exact Fast.sp unit unit fun D _ ↦ Run.yes D

end

private def pad (e : Fin m ↪ Fin n) (A : Matrix (Fin k) (Fin m) ℤ) :
    Matrix (Fin k) (Fin n) ℤ := Matrix.of fun i ↦ Function.extend e (A i) 0

private theorem pad_at (e : Fin m ↪ Fin n) (A : Matrix (Fin k) (Fin m) ℤ) (i j) :
    pad e A i (e j) = A i j := e.injective.extend_apply (A i) 0 j

private theorem pad_out (e : Fin m ↪ Fin n) (A : Matrix (Fin k) (Fin m) ℤ) (i j)
    (h : j ∉ Set.range e) : pad e A i j = 0 := by
  change Function.extend e (A i) (0 : Fin n → ℤ) j = 0
  simp [Function.extend,show ¬∃ l, e l = j from h]

private theorem pad_mul (e : Fin m ↪ Fin n) (A : Matrix (Fin k) (Fin m) ℤ) (x : Fin n → ℤ) :
    pad e A *ᵥ x = A *ᵥ (fun i ↦ x (e i)) := by
  ext i
  change ∑ j, pad e A i j * x j = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (f := fun j ↦ pad e A i j * x j)
    (by intro j _ hj; rw [pad_out e _ _ _ (by simpa using hj),zero_mul]),
    Finset.sum_image e.injective.injOn]
  simp [pad_at,mulVec,dotProduct]

private theorem pad_ker (e : Fin m ↪ Fin n) (A : Matrix (Fin k) (Fin m) ℤ) (x : Fin n → ℚ) :
    x ∈ kernel (pad e A) ↔ (fun i ↦ x (e i)) ∈ kernel A := by
  have eq : overQ (pad e A) *ᵥ x = overQ A *ᵥ (fun j ↦ x (e j)) := by
    ext i
    change ∑ j, (pad e A i j : ℚ) * x j = _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))
      (f := fun j ↦ (pad e A i j : ℚ) * x j)
      (by intro j _ hj; rw [pad_out e _ _ _ (by simpa using hj),Int.cast_zero,zero_mul]),
      Finset.sum_image e.injective.injOn]
    simp [pad_at,mulVec,dotProduct,overQ]
  exact (congrArg (· = 0) eq).to_iff

private theorem pad_code {Ω : Type 1} {E : Env Ω} {n m k : Ω → ℕ}
    {e : ∀ i, Fin (m i) ↪ Fin (n i)} {A : ∀ i, Matrix (Fin (k i)) (Fin (m i)) ℤ}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (len : Fast E (fun i ↦ .idx (n i)))
    (col : Fast E (fun i ↦ .vec (m i) fun j ↦ .idx (e i j).val))
    (mat : Fast E (fun i ↦ .integerMatrix (A i))) :
    Fast E (fun i ↦ .integerMatrix (pad (e i) (A i))) := by
  refine Fast.sp unit (len.pair (col.pair mat)) fun _ z ↦ z.snd.snd.len.vec fun _ r j ↦ ?_
  have row := (z.snd.snd.pull r).get (i := fun i ↦ i.2) j
  refine (z.fst.pull r).vec fun _ t l ↦ ?_
  refine ((row.len.pull t).sumQ (x := fun i k ↦ if e i.1.1 k = i.2 then
    (A i.1.1 i.1.2 k : ℚ) else 0) ?_).congr fun i ↦ congrArg Value.rat ?_
  · intro D u k
    have a := (z.snd.fst.pull (u.trans (t.trans r))).get (i := fun i ↦ i.2) k
    exact (a.eqFin (l.pull u)).iteQ ((row.pull (u.trans t)).entry k) (Run.zeroQ D)
  dsimp only
  by_cases h : i.2 ∈ Set.range (e i.1.1)
  · obtain ⟨k,eq⟩ := h
    rw [← eq,pad_at]
    simp [(e i.1.1).injective.eq_iff]
  rw [pad_out _ _ _ _ h]
  exact (Finset.sum_eq_zero (fun k _ ↦ ite_eq_right (fun eq ↦ h ⟨k,eq⟩))).trans Int.cast_zero.symm

variable {v r : Bool → ℕ}

private def diag (e : ∀ b, Fin (v b) ↪ Fin n)
    (A : ∀ b, Matrix (Fin (r b)) (Fin (v b)) ℤ) :=
  stack (pad (e false) (A false)) (pad (e true) (A true))

private theorem bound (e : ∀ b, Fin (v b) ↪ Fin n)
    (A : ∀ b, Matrix (Fin (r b)) (Fin (v b)) ℤ)
    {K : ℕ} (h : ∀ b, EntriesAtMost (A b) K) : EntriesAtMost (diag e A) K := by
  intro i j
  have le b i : (pad (e b) (A b) i j).natAbs ≤ K := by
    by_cases hj : j ∈ Set.range (e b)
    · obtain ⟨k,rfl⟩ := hj
      rw [pad_at]; exact h b _ _
    simp [pad_out _ _ _ _ hj]
  cases i using Fin.addCases with
  | left i => simpa [diag] using le false i
  | right i => simpa [diag] using le true i

private theorem ker (e : ∀ b, Fin (v b) ↪ Fin n)
    (A : ∀ b, Matrix (Fin (r b)) (Fin (v b)) ℤ) (x : Fin n → ℚ) :
    x ∈ kernel (diag e A) ↔ ∀ b, (fun j ↦ x (e b j)) ∈ kernel (A b) := by
  rw [diag,Sections.stacked,Submodule.mem_inf,pad_ker,pad_ker,Bool.forall_bool]

private def sides (r : Bool → ℕ) : (Σ b, Fin (r b)) ≃ Fin (r false + r true) :=
  Equiv.trans (show (Σ b, Fin (r b)) ≃ Fin (r false) ⊕ Fin (r true) from {
    toFun := fun z ↦ match z with
      | ⟨false,i⟩ => .inl i
      | ⟨true,i⟩ => .inr i
    invFun := Sum.elim (fun i ↦ ⟨false,i⟩) (fun i ↦ ⟨true,i⟩)
    left_inv := by rintro ⟨(_|_),j⟩ <;> rfl
    right_inv := by rintro (_|_) <;> rfl }) finSumFinEquiv

private theorem diag_mul (e : ∀ b, Fin (v b) ↪ Fin n)
    (A : ∀ b, Matrix (Fin (r b)) (Fin (v b)) ℤ) (x : Fin n → ℤ) (b) (j : Fin (r b)) :
    (diag e A *ᵥ x) (sides r ⟨b,j⟩) = (A b *ᵥ (fun i ↦ x (e b i))) j := by
  rw [← pad_mul (e b) (A b) x]
  cases b
  · change (diag e A *ᵥ x) (Fin.castAdd _ j) = _
    simp [diag,mulVec,dotProduct]
  change (diag e A *ᵥ x) (Fin.natAdd _ j) = _
  simp [diag,mulVec,dotProduct]

/-- A family of local rows, with the corresponding numbering on the
disjoint union after omitting zero-dimensional factors. -/
private theorem indexing (e : ∀ b, Fin (v b) ↪ Fin n)
    (bij : Function.Bijective (fun z : Σ b, Fin (v b) ↦ e z.1 z.2))
    (S : ∀ b, TUBlocks (v b)) (A : ∀ b, Matrix (Fin (r b)) (Fin (v b)) ℤ)
    (pos : ∀ b, 0 < r b → 0 < v b) :
    let B := blocks e bij S
    ∃ f : (Σ j : Fin B.count, Fin (r (B.useKernel j))) ≃ Fin (r false + r true),
      ∀ x j k, (diag e A *ᵥ x) (f ⟨j,k⟩) =
        (A (B.useKernel j) *ᵥ (fun i ↦ x (B.coord ⟨j,i⟩))) k :=
  ⟨(Equiv.ofBijective _ (dropEmpty pos)).trans (sides r),fun x j k ↦
    diag_mul e A x ((keep v).get j) k⟩

private theorem diag_code {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ}
    {v r : Ω → Bool → ℕ} {e : ∀ i b, Fin (v i b) ↪ Fin (n i)}
    {A : ∀ i b, Matrix (Fin (r i b)) (Fin (v i b)) ℤ}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (len : Fast E (fun i ↦ .idx (n i)))
    (col : ∀ b, Fast E (fun i ↦ .vec (v i b) fun j ↦ .idx (e i b j).val))
    (mat : ∀ b, Fast E (fun i ↦ .integerMatrix (A i b))) :
    Fast E (fun i ↦ .integerMatrix (diag (e i) (A i))) := by
  have h (b) := pad_code (e := fun i ↦ e i b) unit len (col b) (mat b)
  exact Fast.sp unit ((h false).pair (h true)) fun _ z ↦ stackProgram z.fst z.snd

end Pairing

namespace Keys

variable {Ω : Type 1} {E : Env Ω} {n m k : Ω → ℕ}

private theorem rk {m n k : ℕ} (L : RationalSpace (Fin n))
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin k) ℤ)
    (h : IntegralBasis B L) :
    (overQ A * overQ B).rank + finrank ℚ ↥(L ⊓ kernel A) = finrank ℚ L := by
  rw [Matrix.rank,Matrix.mulVecLin_mul,LinearMap.range_comp,Matrix.range_mulVecLin,h.2]
  exact Binary.finrank_map_add_finrank_inf_ker L (overQ A).mulVecLin

private theorem codimension {m n k : ℕ} (L R : RationalSpace (Fin n))
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (ker : kernel T = R) (sub : R ⊓ kernel F ≤ L) :
    L ⊓ kernel (stack T F) = R ⊓ kernel F ∧
    finrank ℚ L - finrank ℚ ↥(R ⊓ kernel F) ≤ dist L R + k := by
  have dim := Binary.finrank_map_add_finrank_inf_ker R (overQ F).mulVecLin
  change finrank ℚ (R.map (overQ F).mulVecLin) + finrank ℚ ↥(R ⊓ kernel F) = _ at dim
  have le := Dual.dim_le (R.map (overQ F).mulVecLin)
  have low := Submodule.finrank_mono (inf_le_right : L ⊓ R ≤ R)
  rw [Sections.stacked,ker,inf_eq_right.mpr sub]
  exact ⟨rfl,by unfold dist; omega⟩

/-- Keep independent equations on the columns of a basis of L. The
selected columns give a square nonsingular system for every right side. -/
private theorem select {r : Ω → ℕ} {L : ∀ i, RationalSpace (Fin (n i))}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ}
    {K : ℕ} (h : ∀ i, IntegralBasis (B i) (L i)) (cap : ∀ i, EntriesAtMost (A i) K)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (a : Fast E (fun i ↦ .integerMatrix (A i))) (b : Fast E (fun i ↦ .integerMatrix (B i))) :
    ∃ (u : Ω → ℕ) (H : ∀ i, Matrix (Fin (u i)) (Fin (n i)) ℤ)
      (Y : ∀ i, Matrix (Fin (n i)) (Fin (u i)) ℤ),
      Fast E (fun i ↦ .integerMatrix (H i)) ∧ Fast E (fun i ↦ .integerMatrix (Y i)) ∧
      ∀ i, u i = finrank ℚ (L i) - finrank ℚ ↥(L i ⊓ kernel (A i)) ∧
        L i ⊓ kernel (H i) = L i ⊓ kernel (A i) ∧ EntriesAtMost (H i) K ∧
        LinearMap.range (overQ (Y i)).mulVecLin ≤ L i ∧ (overQ (H i * Y i)).det ≠ 0 := by
  let W := fun i ↦ overQ (A i) * overQ (B i)
  let u := fun i ↦ (W i).rank
  let I := fun i ↦ IP.Greedy.order (W i) ∅ rfl
  let H := fun i ↦ (A i).submatrix (I i) id
  let P := fun i ↦ (W i).submatrix (I i) id
  have rank i : (P i).rank = u i := by
    rw [rank_eq_finrank_span_row,finrank_span_eq_card
      (show LinearIndependent ℚ (P i).row from (IP.Greedy.order_spec (W i) ∅ rfl).2),
      Fintype.card_fin]
  have tr i : (P i)ᵀ.rank = u i := (rank_transpose _).trans (rank i)
  let J := fun i ↦ IP.Greedy.order (P i)ᵀ ∅ (tr i)
  let Y := fun i ↦ (B i).submatrix id (J i)
  have len := Dual.countCols unit b fun i ↦
    ((integralBasis_iff _ _).mp (h i)).dim.symm.trans_le (Dual.dim_le _)
  have w : Fast E (fun i ↦ .mat (W i)) := by
    refine Fast.sp unit (a.pair (b.pair len)) fun D d ↦ ?_
    exact (show SP D (fun i ↦ .mat (overQ (A i))) from d.fst).matrixMul
      (show SP D (fun i ↦ .mat (overQ (B i))) from d.snd.fst) d.snd.snd
  have rows : Fast E (fun i ↦ .indices fun j ↦ (I i j).val) :=
    Fast.sp unit w fun _ d ↦ d.greedyOrder d.len.empty (fun _ ↦ rfl)
  have p : Fast E (fun i ↦ .mat (P i)) :=
    Fast.sp unit (w.pair rows) fun _ d ↦ d.fst.pickRows (R := I) d.snd
  have cols : Fast E (fun i ↦ .indices fun j ↦ (J i j).val) :=
    Fast.sp unit (p.pair len) fun _ d ↦
      (d.fst.transposed d.snd).greedyOrder d.snd.empty tr
  refine ⟨u,H,Y,?_,?_,fun i ↦ ?_⟩
  · refine Fast.sp unit (a.pair rows) fun D d ↦ ?_
    exact (show SP D (fun i ↦ .mat (overQ (A i))) from d.fst).pickRows (R := I) d.snd
  · refine Fast.sp unit (b.pair cols) fun D d ↦ ?_
    exact (show SP D (fun i ↦ .mat (overQ (B i))) from d.fst).pickColumns (C := J) d.snd
  have ha := rk _ (A i) _ (h i)
  change u i + _ = _ at ha
  have hb := rk _ (H i) _ (h i)
  change (P i).rank + _ = _ at hb
  rw [rank] at hb
  refine ⟨by omega,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ (by omega)),
    fun j l ↦ cap i _ _,?_,?_⟩
  · exact inf_le_inf_left _ fun x hx ↦ (show overQ (H i) *ᵥ x = 0 from funext fun j ↦
      congrFun (show overQ (A i) *ᵥ x = 0 from hx) (I i j))
  · rw [range_mulVecLin,← (h i).2]
    exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨J i j,rfl⟩)
  rw [castMM,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  exact (IP.Greedy.order_spec (P i)ᵀ ∅ (tr i)).2

private def inverse {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : (overQ A).det ≠ 0) :
    IP.Lattice.Inverse A :=
  IP.Lattice.Inverse.ofDet (by rwa [← Int.cast_ne_zero (α := ℚ),IP.Lattice.Inverse.detCast])

private def solve {n k : ℕ} (v : IP.Fractions n) (H : Matrix (Fin k) (Fin n) ℤ)
    (Y : Matrix (Fin n) (Fin k) ℤ) (D : IP.Lattice.Inverse (H * Y)) (b : Fin k → ℤ) :
    IP.Fractions n where
  num := (D.den : ℤ) • clearVec v +
    Y *ᵥ (D.num *ᵥ ((factor v : ℤ) • b - H *ᵥ clearVec v))
  den _ := D.den * factor v
  pos _ := Nat.mul_pos D.pos (positive v)

private theorem solve_spec {n k : ℕ} (v : IP.Fractions n) (H : Matrix (Fin k) (Fin n) ℤ)
    (Y : Matrix (Fin n) (Fin k) ℤ) (D : IP.Lattice.Inverse (H * Y))
    (b : Fin k → ℤ) (L : RationalSpace (Fin n)) (sub : LinearMap.range (overQ Y).mulVecLin ≤ L) :
    (solve v H Y D b).val - v.val ∈ L ∧ overQ H *ᵥ (solve v H Y D b).val = intVec ℚ b := by
  let z := (overQ (H*Y))⁻¹ *ᵥ (intVec ℚ b - overQ H *ᵥ v.val)
  have eq : (solve v H Y D b).val = v.val + overQ Y *ᵥ z := by
    have eq₁ : intVec ℚ ((factor v : ℤ) • b - H *ᵥ clearVec v) =
        (factor v : ℚ) • (intVec ℚ b - overQ H *ᵥ v.val) := by
      rw [smul_sub,← mulVec_smul,← cleared,← castVec]
      ext i; simp [intVec]
    have eq₂ : intVec ℚ (Y *ᵥ (D.num *ᵥ ((factor v : ℤ) • b - H *ᵥ clearVec v))) =
        ((D.den : ℚ) * factor v) • (overQ Y *ᵥ z) := by
      rw [castVec,castVec,eq₁,D.num_cast,smul_mulVec,mulVec_smul,mulVec_smul,mulVec_smul,mul_smul]
    have clear : intVec ℚ (solve v H Y D b).num =
        ((D.den : ℚ) * factor v) • (v.val + overQ Y *ᵥ z) := by
      rw [smul_add,← eq₂,mul_smul,← cleared]
      ext i; simp [solve,intVec]
    ext i
    change ((solve v H Y D b).num i : ℚ) / ((D.den * factor v : ℕ) : ℚ) = _
    rw [Nat.cast_mul,div_eq_iff (mul_ne_zero (by exact_mod_cast D.pos.ne') (posQ v).ne'),mul_comm]
    exact congrFun clear i
  rw [eq,add_sub_cancel_left,mulVec_add,mulVec_mulVec z (overQ H) (overQ Y),← castMM]
  refine ⟨sub ⟨z,rfl⟩,?_⟩
  unfold z
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D.rational_ne),one_mulVec,
    add_comm,sub_add_cancel]

private theorem scale {s : Ω → ℕ} {b : ∀ i, Fin (n i) → ℤ}
    (hs : SP E (fun i ↦ .rat (s i))) (hb : SP E (fun i ↦ .integerVector (b i))) :
    SP E (fun i ↦ .integerVector ((s i : ℤ) • b i)) := by
  refine hb.len.vector fun _ r j ↦ ?_
  exact ((hs.pull r).mulQ ((hb.pull r).entry j)).congr fun _ ↦ by simp

private theorem solveCode {v : ∀ i, IP.Fractions (n i)}
    {H : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℤ}
    {Y : ∀ i, Matrix (Fin (n i)) (Fin (k i)) ℤ} {b : ∀ i, Fin (k i) → ℤ}
    (D : ∀ i, IP.Lattice.Inverse (H i * Y i))
    (hv : SP E (fun i ↦ .fractions (v i)))
    (hh : SP E (fun i ↦ .integerMatrix (H i)))
    (hy : SP E (fun i ↦ .integerMatrix (Y i)))
    (hb : SP E (fun i ↦ .integerVector (b i))) :
    SP E (fun i ↦ .fractions (solve (v i) (H i) (Y i) (D i) (b i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (H i * Y i))) := by
    refine ((show SP E (fun i ↦ .mat (overQ (H i))) from hh).matrixMul
      (show SP E (fun i ↦ .mat (overQ (Y i))) from hy) hh.len).congr fun i ↦ ?_
    rw [castMM]
  have inv := mat.integerInverse D
  have x := clearProgram hv
  have sub := (scale (factors hv) hb).subHeights (hh.matrixVecZ x)
  have q := hy.matrixVecZ (inv.snd.matrixVecZ (A := fun i ↦ (D i).num) sub)
  refine ((scale inv.fst x).addHeights q).both (x.len.vector fun _ r _ ↦ ?_)
  exact ((inv.fst.mulQ (factors hv)).pull r).congr fun _ ↦ by simp [solve]

open boxOptimizationOnWholeSpace_aux_range

private theorem covers {n k : ℕ} {K W : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (cap : EntriesAtMost A K) {l u : Fin n → ℤ} (width : ∀ j, u j - l j ≤ W)
    {x} (hx : x ∈ Set.Icc l u) :
    ∃ i, level (A *ᵥ l) (n*(K*W)) i = A *ᵥ x := by
  let p := n * (K*W)
  have bound (i) : |(A *ᵥ x) i - (A *ᵥ l) i| ≤ (p : ℤ) := by
    change |(A *ᵥ x - A *ᵥ l) i| ≤ _
    rw [← mulVec_sub, mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, (K : ℤ) * W := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hx.1 j))]
        have bd : |A i j| ≤ (K : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast cap i j
        exact mul_le_mul bd ((sub_le_sub_right (hx.2 j) _).trans (width j))
          (sub_nonneg.mpr (hx.1 j)) (by positivity)
      _ = _ := by simp [p]
  let j := fun i ↦ (⟨((A *ᵥ x) i - (A *ᵥ l) i + p).toNat,by
    have := abs_le.mp (bound i)
    omega⟩ : Fin (2*p+1))
  refine ⟨finFunctionFinEquiv j,?_⟩
  ext i
  rw [level,Equiv.symm_apply_apply]
  have := abs_le.mp (bound i)
  change (A *ᵥ l) i - (p : ℤ) + (j i).val = _
  dsimp only [j]
  omega

private def takeRows {n m k q : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (V : Fin q → IP.Fractions n) :=
  Finset.univ.filter fun j ↦ exactRhs T (V j) ∧ exactRhs F (V j)

private def items {n k q : ℕ} (F : Matrix (Fin k) (Fin n) ℤ) (V : Fin q → IP.Fractions n) :=
  Value.vec q fun j ↦ .pair (.fractions (V j)) (.integerVector (rhs F (V j)))

private theorem accept {q : Ω → ℕ} {T : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {F : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℤ}
    {V : ∀ i, Fin (q i) → IP.Fractions (n i)}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (ht : Fast E (fun i ↦ .integerMatrix (T i))) (hf : Fast E (fun i ↦ .integerMatrix (F i)))
    (hv : Fast E (fun i ↦ .vec (q i) fun j ↦ .fractions (V i j))) :
    Fast E (fun i ↦ items (F i) (V i ∘ (takeRows (T i) (F i) (V i)).orderEmbOfFin rfl)) := by
  let a := fun i ↦ takeRows (T i) (F i) (V i)
  let entry := fun i (j : Fin (q i)) ↦ Value.pair (.bit (decide (j ∈ a i)))
    (.pair (.fractions (V i j)) (.integerVector (rhs (F i) (V i j))))
  have count := Fast.sp unit hv fun _ z ↦ z.len
  obtain ⟨table,code,spec⟩ := count.tab (P := fun i j y ↦ y = entry i j) (by
    intro D r j
    have v := Fast.sp (r unit) ((r hv).pair j) fun _ z ↦ z.fst.get (i := fun i ↦ i.2) z.snd
    have t := (rhsCode (r unit) (r ht) v).2
    obtain ⟨value,f⟩ := rhsCode (r unit) (r hf) v
    have test : Fast D (fun i ↦ .bit (decide (i.2 ∈ a i.1))) := by
      refine Fast.sp (r unit) (t.pair f) fun _ z ↦ (z.fst.conj z.snd).iff fun i ↦ ?_
      simp [a,takeRows]
    exact ⟨_,test.pair (v.pair value),fun _ ↦ rfl⟩)
  have code' := code.congr fun i ↦ congrArg (Value.vec _) (funext (spec i))
  refine Fast.sp unit code' fun D z ↦ ?_
  have mask : SP D (fun i ↦ .mask (a i)) :=
    z.len.vec fun _ r j ↦ ((z.pull r).get (i := fun i ↦ i.2) j).fst
  have selected := mask.orderedIndices (r := fun i ↦ (a i).card) (fun _ ↦ rfl)
  refine selected.len.vec fun _ r j ↦ ?_
  exact ((z.pull r).get (i := fun i ↦ (a i.1).orderEmbOfFin rfl i.2) ((selected.pull r).indexAt j)).snd

set_option maxHeartbeats 900000 in
private theorem enumerate {u : Ω → ℕ} {D g K : ℕ}
    {T : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} {F : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℤ}
    {H : ∀ i, Matrix (Fin (u i)) (Fin (n i)) ℤ} {Y : ∀ i, Matrix (Fin (n i)) (Fin (u i)) ℤ}
    {v : ∀ i, IP.Fractions (n i)} {L : ∀ i, RationalSpace (Fin (n i))}
    {lo hi : ∀ i, Fin (n i) → ℤ}
    (h : ℕ) (size : ∀ i, u i ≤ h) (cap : ∀ i, EntriesAtMost (H i) K)
    (sub : ∀ i, LinearMap.range (overQ (Y i)).mulVecLin ≤ L i)
    (det : ∀ i, (overQ (H i * Y i)).det ≠ 0)
    (eq : ∀ i, L i ⊓ kernel (H i) = kernel (T i) ⊓ kernel (F i))
    (width : ∀ i j, hi i j - lo i j ≤ ((2*(n i+g)*D : ℕ) : ℤ))
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (ht : Fast E (fun i ↦ .integerMatrix (T i))) (hf : Fast E (fun i ↦ .integerMatrix (F i)))
    (hh : Fast E (fun i ↦ .integerMatrix (H i))) (hy : Fast E (fun i ↦ .integerMatrix (Y i)))
    (hv : Fast E (fun i ↦ .fractions (v i))) (hl : Fast E (fun i ↦ .integerVector (lo i))) :
    ∃ (q : Ω → ℕ) (V : ∀ i, Fin (q i) → IP.Fractions (n i)),
      Fast E (fun i ↦ items (F i) (V i)) ∧ ∀ i,
      q i ≤ (2*(n i*(K*(2*(n i+g)*D)))+1)^h ∧
      (∀ j, (V i j).val - (v i).val ∈ L i) ∧
      (∀ j, exactRhs (T i) (V i j) ∧ exactRhs (F i) (V i j)) ∧
      Function.Injective (fun j ↦ overQ (H i) *ᵥ (V i j).val) ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), intVec ℚ x - (v i).val ∈ L i →
        ∃ j, overQ (H i) *ᵥ (V i j).val = intVec ℚ (H i *ᵥ x) := by
  let p := fun i ↦ n i * (K * (2*(n i+g)*D))
  let b := fun i ↦ level (H i *ᵥ lo i) (p i)
  let inv := fun i ↦ inverse (det i)
  let V := fun i j ↦ solve (v i) (H i) (Y i) (inv i) (b i j)
  let keep := fun i ↦ takeRows (T i) (F i) (V i)
  let f := fun i ↦ (keep i).orderEmbOfFin rfl
  have ps : Fast E (fun i ↦ .idx (p i)) := by
    exact Fast.sp unit hl fun G x ↦ x.len.mul ((Run.const G K).mul
      (((Run.const G 2).mul (x.len.add (Run.const G g))).mul (Run.const G D)))
  have hb := levels h size unit (Fast.sp unit (hh.pair hl) fun _ z ↦ z.fst.matrixVecZ z.snd) ps
  have vs : Fast E (fun i ↦ .vec ((2*p i+1)^u i) fun j ↦ .fractions (V i j)) := by
    refine Fast.sp unit ((hv.pair hh).pair (hy.pair hb)) fun _ z ↦ z.snd.snd.len.vec fun _ r j ↦ ?_
    exact solveCode (Ω := Steps (fun i ↦ (2*p i+1)^u i)) (n := fun i ↦ n i.1)
      (k := fun i ↦ u i.1) (v := fun i ↦ v i.1) (H := fun i ↦ H i.1)
      (Y := fun i ↦ Y i.1) (b := fun i ↦ b i.1 i.2) (fun i ↦ inv i.1) (z.fst.fst.pull r) (z.fst.snd.pull r)
      (z.snd.fst.pull r) ((z.snd.snd.pull r).get (i := fun i ↦ i.2) j)
  refine ⟨fun i ↦ (keep i).card,fun i ↦ V i ∘ f i,accept unit ht hf vs,fun i ↦ ?_⟩
  have valid := fun j ↦ solve_spec (v i) (H i) (Y i) (inv i) (b i j) (L i) (sub i)
  have value j : overQ (H i) *ᵥ (V i j).val = intVec ℚ (b i j) := (valid j).2
  refine ⟨(card_le_univ (keep i)).trans ?_,fun j ↦ (valid (f i j)).1,fun j ↦ ?_,?_,?_⟩
  · rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (size i)
  · exact (mem_filter.mp ((keep i).orderEmbOfFin_mem rfl j)).2
  · intro j l e
    change overQ (H i) *ᵥ (V i (f i j)).val = overQ (H i) *ᵥ (V i (f i l)).val at e
    rw [value,value] at e
    exact (f i).injective (boxOptimizationOnWholeSpace_aux_range.unique _ _ (funext fun a ↦ Int.cast_injective (α := ℚ) (congrFun e a)))
  intro x hx mem
  obtain ⟨j,hj⟩ := covers (H i) (cap i) (width i) hx
  have key : overQ (H i) *ᵥ (V i j).val = intVec ℚ (H i *ᵥ x) :=
    (value j).trans (congrArg _ hj)
  have whole : intVec ℚ x - (V i j).val ∈ kernel (T i) ⊓ kernel (F i) := by
    rw [← eq i]
    refine ⟨?_,?_⟩
    · have h := (L i).sub_mem mem (valid j).1
      rw [sub_sub_sub_cancel_right] at h
      exact h
    change overQ (H i) *ᵥ _ = 0
    rw [mulVec_sub,key,castVec,sub_self]
  have hk : j ∈ keep i := mem_filter.mpr ⟨mem_univ _,exactRhs_of_mem _ _ x whole.1,
    exactRhs_of_mem _ _ x whole.2⟩
  obtain ⟨a,ha⟩ := (show j ∈ Set.range (f i) from by
    rw [show Set.range (f i) = (keep i : Set _) from Finset.range_orderEmbOfFin _ _]; exact hk)
  exact ⟨a,by change overQ (H i) *ᵥ (V i (f i a)).val = _; rw [show f i a = j from ha,key]⟩

end Keys

private structure ProductData (L R : RationalSpace (Fin n)) (K : ℕ) where
  B : EdgeSum n
  k : ℕ
  m : ℕ
  T : Matrix (Fin m) (Fin n) ℤ
  F : Matrix (Fin k) (Fin n) ℤ
  sub : R ⊓ kernel F ≤ L
  eq : kernel T = R
  small : EntriesAtMost T K
  cap : EntriesAtMost F K
  few : k ≤ K
  inj : Function.Injective B.useKernel
  sys : ∀ i, (B.system i).System
  sum : ∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (B.coord ⟨i,j⟩)) ∈ (B.system i).space (B.useKernel i)
  localRows : Fin B.count → ℕ
  index : (Σ i, Fin (localRows i)) ≃ Fin k
  localF : ∀ i, Matrix (Fin (localRows i)) (Fin (B.size i)) ℤ
  diag : ∀ x i j, (F *ᵥ x) (index ⟨i,j⟩) =
    (localF i *ᵥ (fun l ↦ x (B.coord ⟨i,l⟩))) j
  factor : ∀ i, leastModulusPricingForBoxProblem_aux_factor K (B.system i) (B.useKernel i) (localF i)

namespace ProductData

variable {Ω : Type 1} {E : Env Ω} {n m : Ω → ℕ}

private def budget (D h : ℕ) := 1 + D + h + h^2 + 2^h + 2^(2*h^2) * D * 2^h

private def limit (D h : ℕ) := 2*budget D h + budget D h * budget D h

private theorem stack_bound {m n k K : ℕ} {T : Matrix (Fin m) (Fin n) ℤ}
    {F : Matrix (Fin k) (Fin n) ℤ} (a : EntriesAtMost T K) (b : EntriesAtMost F K) :
    EntriesAtMost (stack T F) K := by
  intro i j
  cases i using Fin.addCases with
  | left i => simpa using a i j
  | right i => simpa using b i j

private theorem build {D h : ℕ} {L R : ∀ i, RationalSpace (Fin (n i))}
    {B : ∀ i, EdgeSum (n i)} {v : Ω → Value}
    {Q : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    (close : ∀ i, dist (L i) (R i) ≤ h^2) (low : ∀ i, μ (L i) ≤ D)
    (high : ∀ i, μ (R i) ≤ 2^h) (ker : ∀ i, kernel (Q i) = L i)
    (output : ∀ i, Interface.Output (B i) (R i) h (v i))
    (unit : Fast E (fun _ ↦ Seed.seed true)) (len : Fast E (fun i ↦ .idx (n i)))
    (sz : Fast E (fun i ↦ .idx (E.N i))) (arg : Fast E v)
    (mat : Fast E (fun i ↦ .integerMatrix (Q i))) :
    ∃ P : ∀ i, ProductData (L i) (R i) (limit D h),
      Fast E (fun i ↦ (P i).B.markedOutput) ∧
      Fast E (fun i ↦ .integerMatrix (P i).T) ∧ Fast E (fun i ↦ .integerMatrix (P i).F) := by
  choose a e S w out good rep pack using output
  let C := budget D h
  let K := limit D h
  have bd : 1 ≤ C ∧ h ≤ C ∧ h^2 ≤ C ∧ 2^h ≤ C ∧ 2^(2*h^2) * D * 2^h ≤ C := by
    unfold C budget
    have := Nat.zero_le (2^h)
    have := Nat.zero_le (2^(2*h^2) * D * 2^h)
    omega
  have limit' : 2*C ≤ K ∧ C+C*C ≤ K := by
    change 2*C ≤ 2*C+C*C ∧ C+C*C ≤ 2*C+C*C
    omega
  have bij i := Sections.coord (e i) (B i) (fun b ↦ (good i b).1)
  have sep i b c (ne : b ≠ c) : Disjoint (Set.range (e i b)) (Set.range (e i c)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨j,rfl⟩ ⟨l,hj⟩
    have eq : (⟨c,l⟩ : Σ b, Fin (a i b)) = ⟨b,j⟩ := (bij i).1 hj
    exact ne (congrArg Sigma.fst eq.symm)
  have dense (b) : Fast E (fun i ↦ Sparse.dense (S i b) (e i b)) := by
    refine Sparse.decode unit sz ?_ (fun i ↦ (good i b).2.2.1) (fun i ↦ (good i b).2.1)
    cases b
    · exact (arg.congr out).fst
    exact (arg.congr out).snd
  have bit (b : Bool) : Fast E (fun _ ↦ .bit b) := by
    cases b
    · exact Fast.sp unit unit fun D _ ↦ Run.no D
    exact Fast.sp unit unit fun D _ ↦ Run.yes D
  choose t k T F ht hf spec using fun b ↦
    Dual.equations (S := fun i ↦ S i b) (e := fun i ↦ e i b) (b := fun _ ↦ b)
      bd.1 K limit'.2 (fun i ↦ (good i b).2.2.2.1)
      (fun i ↦ Pairing.partPacking (S := S i) (pack i) (by omega) b)
      (fun i ↦ (good i b).2.2.2.2.2.trans bd.2.2.2.1)
      (fun i ↦ (Sections.cap (close i) (low i) (high i) (e i b)).trans bd.2.2.2.2)
      (fun i ↦ (close i).trans bd.2.2.1)
      (fun i ↦ Sections.factor (e i) (sep i) (R i) (rep i) b) ker
      unit (dense b).snd (bit b) mat (dense b).fst
  let Ta := fun i b ↦ T b i
  let Fa := fun i b ↦ F b i
  have indices (i) := Pairing.indexing (e i) (bij i) (S i) (Fa i)
    (fun b pos ↦ pos.trans_le (spec b i).2.1)
  choose f eq using indices
  let P : ∀ i, ProductData (L i) (R i) K := fun i ↦ {
    B := Pairing.blocks (e i) (bij i) (S i)
    k := k false i + k true i
    m := t false i + t true i
    T := Pairing.diag (e i) (Ta i)
    F := Pairing.diag (e i) (Fa i)
    sub := by
      intro x hx
      have a := (rep i x).mp hx.1
      have b := (Pairing.ker _ _ _).mp hx.2
      exact (Sections.subspace (e i) (bij i) (L i ⊓ R i) x (fun j ↦
        (spec j i).2.2.2.2.2.2 ▸ (show (fun l ↦ x (e i j l)) ∈
          (S i j).space j ⊓ kernel (F j i) from ⟨a j,b j⟩))).1
    eq := by
      ext x
      rw [Pairing.ker,rep]
      exact forall_congr' fun b ↦ by unfold Ta; rw [(spec b i).2.2.2.2.2.1]
    small := Pairing.bound _ _ fun b j l ↦ ((spec b i).2.2.1 j l).trans (by omega)
    cap := Pairing.bound _ _ fun b ↦ (spec b i).2.2.2.1
    few := by have := (spec false i).1; have := (spec true i).1; omega
    inj := Pairing.unique _
    sys := fun j ↦ (good i _).2.2.1
    sum := Pairing.direct (e i) (bij i) (S i) (R i) (rep i)
    localRows := fun j ↦ k ((Pairing.keep (a i)).get j) i
    index := f i
    localF := fun j ↦ Fa i ((Pairing.keep (a i)).get j)
    diag := eq i
    factor := fun j ↦ (spec ((Pairing.keep (a i)).get j) i).2.2.2.2.1 }
  exact ⟨P,Pairing.explicit (e := e) (S := S) bij unit dense,
    Pairing.diag_code (e := e) (A := Ta) unit len (fun b ↦ (dense b).fst) ht,
    Pairing.diag_code (e := e) (A := Fa) unit len (fun b ↦ (dense b).fst) hf⟩

end ProductData

namespace Instance

variable {D g : ℕ}

private structure Cut (I : Instance D g) where
  lo : Fin I.n → ℤ
  hi : Fin I.n → ℤ
  price : Fin I.n → ℤ
  save : Option (Fin I.n → ℤ)
  width : ∀ j, hi j - lo j ≤ ((2*(I.n+g)*D : ℕ) : ℤ)
  narrows : ∀ S : Slices I.n, S.ℓ = lo → S.u = hi → S.p = price → S.direction = save →
    S.Narrows I.B I.L (2*(I.n+g)*D)

private def Cut.tag {I : Instance D g} (C : Cut I) :=
  Value.pair (.bit true) (.pair (.pair (.integerVector C.lo) (.integerVector C.hi))
    (.pair (.bit C.save.isSome) (match C.save with
      | none => .bit false
      | some w => .integerVector w)))

private def Cut.header {I : Instance D g} (C : Cut I) :=
  Value.pair (.pair (.integerVector C.lo) (.integerVector C.hi))
    (.pair (.integerVector C.price) (.ofList .integerVector C.save.toList))

private def Cut.agrees {I : Instance D g} (C : Cut I) :=
  C.price = if C.save.isSome then 0 else I.B.profit

private theorem extract (I : Instance D g) {z : Value}
    (ok : I.B.Narrowed I.L (2*(finrank ℚ I.L+g-1)*D) z) :
    (z = .pair (.bit false) (.bit false) ∧ I.B.Correct I.L .infeasible) ∨
      ∃ C : Cut I, z = C.tag ∧ C.agrees := by
  rcases ok with bad|⟨l,u,tag,rfl,le,hl,hu,bound,feas,save⟩
  · exact .inl bad
  right
  have width j : u j - l j ≤ ((2*(I.n+g)*D : ℕ) : ℤ) := by
    have := Dual.dim_le I.L
    exact (bound j).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))))
  rcases save with ⟨rfl,keep⟩|⟨w,rfl,lattice,lab,p,recede,restore⟩
  · refine ⟨⟨l,u,I.B.profit,none,width,?_⟩,rfl,rfl⟩
    intro S a b c d
    rw [Slices.Narrows,a,b,c,d]
    exact ⟨le,hl,hu,width,feas,.inl ⟨⟨rfl,rfl⟩,keep⟩⟩
  refine ⟨⟨l,u,0,some w,width,?_⟩,rfl,rfl⟩
  intro S a b c d
  rw [Slices.Narrows,a,b,c,d]
  exact ⟨le,hl,hu,width,feas,.inr ⟨w,⟨rfl,rfl⟩,lattice,lab,p,recede,restore⟩⟩

variable {Ω : Type 1} {E : Env Ω} {I : Ω → Instance D g}

private theorem header {C : ∀ i, Cut (I i)} (src : Fast E (fun i ↦ (I i).src))
    (tag : Fast E (fun i ↦ (C i).tag)) (h : ∀ i, (C i).agrees) :
    Fast E (fun i ↦ (C i).header) := by
  have box := src.snd.snd.snd
  have unit := src.fst
  have p := box.snd.snd.snd.fst
  have test : Fast E (fun i ↦ .bit (decide ((C i).save.isSome = true))) :=
    tag.snd.snd.fst.congr fun _ ↦ by simp
  refine tag.snd.fst.pair (Fast.branch test ?_ ?_)
  · have raw := tag.snd.snd.snd.on (fun i ↦ (C i).save.isSome = true)
    refine Fast.sp (unit.on _) ((p.on _).pair raw) fun G z ↦
      (z.fst.len.zeroHeights.both (Sparse.singleton z.snd)).congr fun i ↦ ?_
    have eq := i.2
    rw [show (C i.val).price = 0 from (h i.val).trans (ite_eq_left eq)]
    cases e : (C i.val).save with
    | none => simp [e] at eq
    | some w =>
      refine congrArg (Value.pair _) (Value.vec_eq rfl fun j k _ ↦ ?_)
      change Fin 1 at j k
      rw [Subsingleton.elim j 0,Subsingleton.elim k 0]
      rfl
  refine Fast.sp (unit.on _) (p.on _) fun G z ↦ (z.both (Sparse.nil G)).congr fun i ↦ ?_
  have eq := i.2
  rw [show (C i.val).price = (I i.val).B.profit from (h i.val).trans (ite_eq_right eq)]
  cases e : (C i.val).save with
  | none => exact congrArg (Value.pair _) (Value.vec_eq rfl fun j _ _ ↦ Fin.elim0 j)
  | some w => simp [e] at eq

end Instance

namespace ProductData

private theorem integer {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℤ) : x ∈ kerZ T ↔ intVec ℚ x ∈ kernel T := by
  change T *ᵥ x = 0 ↔ overQ T *ᵥ intVec ℚ x = 0
  rw [← castVec]
  simp [intVec,funext_iff]

private theorem translate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : IP.Fractions n) (hb : Keys.exactRhs A v) (x : Fin n → ℤ) :
    intVec ℚ x - v.val ∈ kernel A ↔ A *ᵥ x = Keys.rhs A v := by
  change overQ A *ᵥ (intVec ℚ x - v.val) = 0 ↔ _
  rw [mulVec_sub, sub_eq_zero, hb,← castVec]
  simp [intVec,funext_iff]

private def amount (D g K n : ℕ) := (2*(n*(K*(2*(n+g)*D)))+1)^(K+K)

private theorem count (D g K : ℕ) : ∃ d, ∀ n, amount D g K n ≤ (n+2)^d := by
  have hn : Time (fun i : ℕ ↦ i) (fun i ↦ i) := Small.base
  have hw := ((Small.const 2).mul (hn.add (.const g))).mul (.const D)
  exact Time.bound ((((Small.const 2).mul (hn.mul ((Small.const K).mul hw))).add (.const 1)).pow (K+K))

variable {Ω : Type 1} {E : Env Ω} {D g h d : ℕ} {I : Ω → Instance D g}

set_option maxHeartbeats 750000 in
private theorem assemble (hD : 1 ≤ D)
    (bound : ∀ n, amount D g (limit D h) n ≤ (n+2)^d)
    {R : ∀ i, RationalSpace (Fin (I i).n)}
    {B : ∀ i, EdgeSum (I i).n} {v : Ω → Value} {C : ∀ i, Instance.Cut (I i)}
    (close : ∀ i, dist (I i).L (R i) ≤ h^2)
    (high : ∀ i, μ (R i) ≤ 2^h)
    (output : ∀ i, Interface.Output (B i) (R i) h (v i))
    (src : Fast E (fun i ↦ (I i).src))
    (sz : Fast E (fun i ↦ .idx (E.N i)))
    (arg : Fast E v) (head : Fast E (fun i ↦ (C i).header)) :
    Solves E (fun i ↦ Compiled g (limit D h) d (I i)) := by
  let K := limit D h
  have hk : h^2 ≤ K := by
    have : h^2 ≤ budget D h := by
      unfold budget
      have := Nat.zero_le (2^h)
      have := Nat.zero_le (2^(2*h^2) * D * 2^h)
      omega
    unfold K limit
    omega
  have unit := src.fst
  have base := src.snd.snd.snd.fst
  have len := Fast.sp unit base fun _ z ↦ z.fst.len
  obtain ⟨r,t,Φ,Q,hΦ,hQ,basis⟩ := Dual.basisCode hD (fun i ↦ (I i).L)
    (fun i ↦ (I i).A) (fun i ↦ (I i).desc) (fun i ↦ (I i).cap) unit len src.snd.fst
  obtain ⟨P,hB,hT,hF⟩ := build close (fun i ↦ (I i).cap) high (fun i ↦ (basis i).2.1)
    output unit len sz arg hQ
  have stackCode : Fast E (fun i ↦ .integerMatrix (stack (P i).T (P i).F)) :=
    Fast.sp unit (hT.pair hF) fun _ z ↦ stackProgram z.fst z.snd
  obtain ⟨u,H,Y,hH,hY,gains⟩ := Keys.select (A := fun i ↦ stack (P i).T (P i).F)
    (B := Φ) (L := fun i ↦ (I i).L) (fun i ↦ (basis i).1)
    (fun i ↦ stack_bound (P i).small (P i).cap) unit stackCode hΦ
  have dim i := Keys.codimension (I i).L (R i) (P i).T (P i).F (P i).eq (P i).sub
  have le (i) : u i ≤ K+K := by
    rw [(gains i).1,(dim i).1]
    exact (dim i).2.trans (Nat.add_le_add ((close i).trans hk) (P i).few)
  have eq (i) : (I i).L ⊓ kernel (H i) = R i ⊓ kernel (P i).F :=
    (gains i).2.1.trans (dim i).1
  obtain ⟨q,V,items,ok⟩ := Keys.enumerate (D := D) (g := g) (T := fun i ↦ (P i).T)
    (F := fun i ↦ (P i).F) (H := H) (Y := Y) (v := fun i ↦ (I i).B.y₀)
    (L := fun i ↦ (I i).L) (lo := fun i ↦ (C i).lo) (hi := fun i ↦ (C i).hi)
    (K+K) le (fun i ↦ (gains i).2.2.1) (fun i ↦ (gains i).2.2.2.1)
    (fun i ↦ (gains i).2.2.2.2) (fun i ↦ by rw [(P i).eq,eq])
    (fun i ↦ (C i).width) unit hT hF hH hY base head.fst.fst
  let S : ∀ i, Slices (I i).n := fun i ↦
    ⟨(C i).lo,(C i).hi,(C i).price,(C i).save,(P i).B,(P i).k,(P i).F,q i,V i,
      fun j ↦ Keys.rhs (P i).F (V i j)⟩
  have yes := Fast.sp unit unit fun D _ ↦ Run.yes D
  have out : Fast E (fun i ↦ (S i).output) :=
    head.fst.pair (head.snd.pair (hB.pair (hF.pair items)))
  refine ⟨_,yes.pair out,fun i ↦ .inr ⟨S i,R i,rfl,(C i).narrows _ rfl rfl rfl rfl,
    (close i).trans hk,?_,(ok i).1.trans (bound _),?_⟩⟩
  · obtain ⟨_,mem,rhs,inj,cover⟩ := ok i
    exact ⟨⟨(P i).inj,(P i).sys,(P i).sum,(P i).few,(P i).cap,u i,H i,eq i,mem,
      fun j ↦ (rhs j).2,inj,cover⟩⟩
  intro j
  refine ⟨(P i).m,(P i).T,Keys.rhs (P i).T (V i j),(P i).localRows,(P i).index,(P i).localF,
    ?_,?_,(P i).diag,(P i).factor⟩
  · intro z
    exact (show intVec ℚ z - (V i j).val ∈ R i ↔ intVec ℚ z - (V i j).val ∈ kernel (P i).T
      from by rw [(P i).eq]).trans (translate _ _ ((ok i).2.2.1 j).1 z)
  intro z
  rw [integer,(P i).eq]

end ProductData

namespace Instance

private theorem size {D g : ℕ} {E : Env (Instance D g)} (h : E.N = N)
    (src : Fast E (fun i ↦ i.src)) : Fast E (fun i ↦ .idx (E.N i)) := by
  have a (i : Instance D g) :
      ∃ b y, i.A.input = .pair (.bit b) (.pair (.idx i.r) y) := by
    cases i.A <;> exact ⟨_,_,rfl⟩
  choose b y eq using a
  exact Fast.sp src.fst (src.snd.snd.snd.fst.pair (src.snd.fst.congr eq)) fun _ z ↦
    (z.fst.fst.len.add z.snd.snd.fst).congr fun i ↦ by rw [h]; rfl

private theorem complete {D : ℕ} (hD : 1 ≤ D) (h : ℕ) :
    ∃ K : ℕ, ∀ g : ℕ, 1 ≤ g → ∃ d, Finish D g h K d := by
  refine ⟨ProductData.limit D h,fun g _ ↦ ?_⟩
  obtain ⟨d,bound⟩ := ProductData.count D g (ProductData.limit D h)
  refine ⟨d,?_⟩
  intro E he x hx ok
  choose z R F v eq narrow dist cap output using ok
  have input := hx.congr eq
  have flag (i : Instance D g) :
      ∃ b y, z i = .pair (.bit b) y ∧
        (b = true → ∃ C : Cut i, z i = C.tag ∧ C.agrees) ∧
        (b ≠ true → i.B.Correct i.L .infeasible) := by
    rcases extract i (narrow i) with ⟨e,bad⟩|⟨c,e,a⟩
    · exact ⟨false,_,e,by simp,fun _ ↦ bad⟩
    exact ⟨true,_,e,fun _ ↦ ⟨c,e,a⟩,fun ne ↦ (ne rfl).elim⟩
  choose b y tag data bad using flag
  let P := fun i ↦ b i = true
  have test : Fast E (fun i ↦ .bit (decide (P i))) :=
    (input.snd.fst.congr tag).fst.congr fun i ↦ by simp [P]
  refine Solves.branch test ?_ ?_
  · choose C same match' using fun i : Subtype P ↦ data i.1 i.2
    have head := header (I := Subtype.val) (C := C) (input.fst.on P)
      ((input.snd.fst.on P).congr same) match'
    exact ProductData.assemble (I := Subtype.val) (h := h)
      (R := fun i ↦ R i.1) (B := fun i ↦ F i.1) (C := C)
      hD bound (fun i ↦ dist i.1) (fun i ↦ cap i.1) (fun i ↦ output i.1)
      (input.fst.on P) ((size he input.fst).on P) (input.snd.snd.on P) head
  have no := Fast.sp input.fst.fst input fun G _ ↦ Run.no G
  exact ⟨_,no.on _,fun i ↦ .inl ⟨rfl,bad i.1 i.2⟩⟩

end Instance
end leastModulusPricingForBoxProblem_aux_estimates
end leastModulusPricingForBoxProblem_aux_data
open leastModulusPricingForBoxProblem_aux_data
open leastModulusPricingForBoxProblem_aux_estimates in
/-- Corollary 1.4 (Least-modulus pricing for the box problem), proved in Section 18.5.
Narrow the box as in Lemma 2.8 and partition the remaining feasible set into
polynomially many slices. On each return the least modulus and an exact price
certificate using at most |FX| + m linear optimizations. Preparation and all
slice searches, including their subroutines, are strongly polynomial. -/
theorem leastModulusPricingForBoxProblem (D : ℕ) (hD : 1 ≤ D) :
    ∃ K : ℕ, ∀ g : ℕ, 1 ≤ g → ∃ (M d e : ℕ) (prepare search solve : Program),
      ∀ {n r : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n r) (B : Box n),
        A.Describes L → μ L ≤ D → B.labels.m ≤ g →
        let input := B.problemInput A
        StrongRun prepare d e (n + r) input fun out ↦
          (out = .bit false ∧ B.Correct L .infeasible) ∨
          ∃ (S : Slices n) (R : RationalSpace (Fin n)), out = .pair (.bit true) S.output ∧
            S.Narrows B L (2 * (n + g) * D) ∧ dist L R ≤ K ∧
            S.Partitions B L R K ∧ S.count ≤ (n + 2)^d ∧
            ∀ i : Fin S.count,
              withOracle (S.chargedRequest B R i solve) search
                (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)) fun cost price ↦
                  ∃ m ≤ M, PriceReply (S.X B R i) S.F (S.t i) S.p S.ℓ S.u m price ∧
                    cost.calls ≤ (S.F.mulVec '' S.X B R i).ncard + m ∧
                    cost.time ≤ (n + r + 2)^d ∧
                    cost.bits ≤ (n + r + (start input).width + 2)^e := by
  obtain ⟨pricing,opsDegree,price⟩ := leastModulusPricingForBoxProblem_aux_search
  choose exponentTime registers pricingRun using price
  choose batch splits using leastModulusPricingForBoxProblem_aux_splits
  let search := Program.comp pricing (.code (.rational (.prim .fst)))
  suffices assembled :
      ∃ K : ℕ, ∀ g : ℕ, 1 ≤ g →
        let M := leastModulusPricingForBoxProblem_aux_upper K g (batch K)
        ∃ (d e : ℕ) (prepare solve : Program),
        ∀ {n r : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n r) (B : Box n),
          A.Describes L → μ L ≤ D → B.labels.m ≤ g →
          let input := boxPricingInput A B
          StrongRun prepare d e (n + r) input fun out ↦
            (out = .bit false ∧ B.Correct L .infeasible) ∨
            ∃ (S : Slices n) (R : RationalSpace (Fin n)), out = .pair (.bit true) S.output ∧
              S.Narrows B L (2 * (n + g) * D) ∧ dist L R ≤ K ∧
              S.Partitions B L R K ∧ S.count ≤ (n + 2)^d ∧
              ∀ i : Fin S.count, ∃ L₀ H J : ℕ,
                leastModulusPricingForBoxProblem_aux_equations S R i K ∧
                let m₀ := 2 * (S.k + 1) * scaledBound B.labels.G (batch K+1).factorial
                let width := (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)).width
                let levels := (2 * (n * (K * (2 * (n+g) * D))) + 1)^S.k
                width ≤ L₀ ∧
                leastModulusPricingForBoxProblem_aux_service S B R i solve m₀ L₀ H J ∧
                (∀ j ≤ m₀,
                  (n + levels + j + 2)^(exponentTime S.k) * (H+1) +
                    (4 * (M + S.k + n + 5))^2 + 1 ≤ (n + r + 2)^d ∧
                  (n + S.k + width + j.size + 2)^(registers S.k) ≤ L₀) ∧
                max L₀ J ≤ (n + r + (start input).width + 2)^e by
    obtain ⟨K,assemble⟩ := assembled
    refine ⟨K,fun g hg ↦ ?_⟩
    let M := leastModulusPricingForBoxProblem_aux_upper K g (batch K)
    obtain ⟨d,e,prepare,solve,run⟩ := assemble g hg
    refine ⟨M,d,e,prepare,search,solve,?_⟩
    intro n r L A B desc bound order input
    obtain ⟨cost,out,exec,calls,time,bits,answer⟩ := run L A B desc bound order
    refine ⟨cost,out,exec,calls,time,bits,?_⟩
    rcases answer with bad | ⟨S,R,eq,box,dist,part,count,queries⟩
    · exact Or.inl bad
    refine Or.inr ⟨S,R,eq,box,dist,part,count,?_⟩
    intro i
    obtain ⟨L₀,H,J,data,size,service,budget,space⟩ := queries i
    obtain ⟨m,T,v,rows,f,F,translate,ker,diag,factors⟩ := data
    have cap := leastModulusPricingForBoxProblem_aux_cap K g (batch K) B order part.2.2.2.1
    have split := fun j ↦ splits K _ _ _ (part.2.1 j) (factors j)
    let Y := fun j ↦ lattice ((S.blocks.system j).space (S.blocks.useKernel j))
    have mem (z) : z ∈ kerZ T ↔
        ∀ j, (fun l ↦ z (S.blocks.coord ⟨j,l⟩)) ∈ Y j := by
      rw [ker]
      exact part.2.2.1 _
    have same : labelledBox T v (leastModulusPricingForBoxProblem_aux_label B) B.labels.r
        S.ℓ S.u = S.X B R i := by
      ext z
      change S.ℓ ≤ z ∧ z ≤ S.u ∧ T *ᵥ z = v ∧ label B.labels z = B.labels.r ↔
        intVec ℚ z - (S.v i).val ∈ R ∧ S.ℓ ≤ z ∧ z ≤ S.u ∧ label B.labels z = B.labels.r
      rw [translate]
      tauto
    have spec := pricingRun S.k T S.F v (S.t i) (leastModulusPricingForBoxProblem_aux_label B)
      B.labels.r S.p S.ℓ S.u box.1 box.2.2.2.1 part.2.2.2.2.1 S.blocks.coord f Y F mem diag split
    dsimp only at spec
    rw [same] at spec
    obtain ⟨levels,go⟩ := spec
    refine leastModulusPricingForBoxProblem_aux_install (degree := opsDegree) (d := exponentTime S.k) (e := registers S.k)
      service size cap ?_ space (go true)
    intro j hj
    obtain ⟨work,lim⟩ := budget j hj
    refine ⟨le_trans ?_ work,lim⟩
    gcongr
  suffices prepared :
      ∃ K : ℕ, ∀ g : ℕ, 1 ≤ g →
        let M := leastModulusPricingForBoxProblem_aux_upper K g (batch K)
        ∃ (d e : ℕ) (prepare solve : Program),
        ∀ {n r : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n r) (B : Box n),
          A.Describes L → μ L ≤ D → B.labels.m ≤ g →
          StrongRun prepare d e (n + r) (boxPricingInput A B) fun out ↦
            (out = .bit false ∧ B.Correct L .infeasible) ∨
            ∃ (S : Slices n) (R : RationalSpace (Fin n)), out = .pair (.bit true) S.output ∧
              S.Narrows B L (2 * (n + g) * D) ∧ dist L R ≤ K ∧
              S.Partitions B L R K ∧ S.count ≤ (n + 2)^d ∧
              ∀ i : Fin S.count, leastModulusPricingForBoxProblem_aux_equations S R i K ∧
                Service A S B R i solve M d e by
    obtain ⟨K,build⟩ := prepared
    refine ⟨K,?_⟩
    intro g hg M
    obtain ⟨d,e,prepare,solve,run⟩ := build g hg
    obtain ⟨d',e',hd,he,ht,hb⟩ := bounds D g K M d e exponentTime registers
    refine ⟨d',e',prepare,solve,?_⟩
    intro n r L A B desc hμ order input
    obtain ⟨a,out,exec,calls,time,bits,result⟩ := run L A B desc hμ order
    refine ⟨a,out,exec,calls,time.trans (Nat.pow_le_pow_right (by omega) hd),
      bits.trans (Nat.pow_le_pow_right (by omega) he),?_⟩
    rcases result with h|⟨S,R,rfl,nn,dist,part,count,valid⟩
    · exact .inl h
    refine .inr ⟨S,R,rfl,nn,dist,part,count.trans (Nat.pow_le_pow_right (by omega) hd),?_⟩
    intro i
    obtain ⟨data,good⟩ := valid i
    let U := n+r+(start input).width
    have hcap := leastModulusPricingForBoxProblem_aux_cap K g (batch K) B order part.2.2.2.1
    have out : S.output.width ≤ (U+2)^e := (le_max_right ..).trans <|
      (ProgramBounds.execSize exec).2.2.2.trans bits
    let w := (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)).width
    have hw : w ≤ (U+2)^e :=
      (inputSize (A := A) (B := B) i).trans <| max_le
        ((ProgramBounds.execSize exec).2.1.trans bits) out
    obtain ⟨hL,hj⟩ := sizes (n := n) (M := M) registers hw part.2.2.2.1
      (by unfold U; omega)
    refine ⟨limit K M e U registers,_,_,data,hL,useService hcap good out,?_,hb U⟩
    exact fun j le ↦ ⟨ht _ _ _ _ (Nat.le_add_right _ _) part.2.2.2.1 (le.trans hcap),
      hj j (le.trans hcap)⟩
  obtain ⟨h,initial⟩ := Instance.initial D hD
  suffices complete : ∃ K : ℕ, ∀ g : ℕ, 1 ≤ g → ∃ d, Finish D g h K d by
    obtain ⟨K,build⟩ := complete
    refine ⟨K,?_⟩
    intro g hg M
    obtain ⟨dc,finish⟩ := build g hg
    obtain ⟨v,hv,ok⟩ := initial g hg
    obtain ⟨y,⟨p,a,exec,calls,time,e',bits⟩,res⟩ := finish _ rfl v hv ok
    obtain ⟨d',ht⟩ := time.bound
    have hm : 1 ≤ M := by
      change 0 < leastModulusPricingForBoxProblem_aux_upper K g (batch K)
      unfold leastModulusPricingForBoxProblem_aux_upper
      have := Nat.factorial_pos (batch K + 1)
      dsimp only
      positivity
    obtain ⟨d,e,solve,serve⟩ := Split.Query.service d' g K M hg hm
    refine ⟨max dc (max d d'),max e e',p,solve,?_⟩
    intro n r L A B desc cap order
    let I : Instance D g := ⟨n,r,L,A,B,desc,cap,order⟩
    have hb := bits I I.src.width le_rfl
    refine ⟨a I,y I,exec I,calls I,(ht I).trans
      (Nat.pow_le_pow_right (by omega) ((le_max_right ..).trans (le_max_right ..))),hb.trans
      (Nat.pow_le_pow_right (by omega) (le_max_right ..)),?_⟩
    rcases res I with bad|⟨S,R,eq,box,dis,⟨tr⟩,cnt,go⟩
    · exact .inl bad
    have len : S.output.words ≤ (n+r+2)^d' := by
      have u := (ProgramBounds.execSize (exec I)).2.2.1.trans (ht I)
      rw [eq] at u
      exact le_trans ((Nat.le_add_left ..).trans (Nat.le_succ _)) u
    exact .inr ⟨S,R,eq,box,dis,tr.partition box,cnt.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left ..)),fun i ↦
        ⟨go i,raiseService ((le_max_left ..).trans (le_max_right ..)) (le_max_left ..)
          (serve A S B L R i order len tr (go i))⟩⟩
  exact Instance.complete hD h

end GroupOptimization.DeltaModularIP.StableBox
end

import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NarrowBoxes
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSet
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.BoxOptimizationOnWholeSpaceHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.MinorBoundOfSystem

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

namespace boxOptimizationOnWholeSpace_aux_parts

open Shared Finset minorBoundOfSystem_aux_Proof

variable {S : TUBlocks n}

/-- The coupling of a private kernel vector is zero away from the
terminals. It suffices to check the fundamental circuit directions. -/
private theorem off (sys : S.System) (i : Fin S.t) (v : Fin S.v)
    (absent : (S.Λ i).sign v = none) (x : S.part i → ℚ) (hx : x ∈ kernel (S.block i)) :
    (overQ (S.coupling i) *ᵥ x) v = 0 := by
  let L := kernel (S.block i)
  obtain ⟨I,hI,_⟩ := ((projectionsSectionsAndReduction.1 L ∅).2.2.2 2).2.1
  obtain ⟨A,hA⟩ := Cap.exists_presentation L
  obtain ⟨T,hT,_,_,cir⟩ := chartsAndSmallBases.1 L Aᵀ I hA hI
  have zero (w) (hw : w ∈ (S.Λ i).entries) : w v = 0 := by
    rcases hw with ⟨_,rfl⟩ | ⟨u,a,hu,rfl⟩
    · rfl
    have h : v ≠ u := by rintro rfl; simp [absent] at hu
    simp [signedUnit,h]
  have mem : x ∈ Submodule.span ℚ (Set.range T.col) := hT.1.2.ge hx
  clear hx
  induction mem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    obtain ⟨z,hz,r,eq⟩ := cir j
    have e : (S.coupling i *ᵥ z) v = 0 := by
      rcases sys.2.2.2 i z hz with h|⟨a,ha,b,hb,h⟩
      · rw [h]; rfl
      rw [h,Pi.sub_apply,zero _ ha,zero _ hb,sub_zero]
    have eq' : overQ (S.coupling i) *ᵥ (fun j ↦ (z j : ℚ)) =
        (fun w ↦ ((S.coupling i *ᵥ z) w : ℚ)) :=
      (funext ((Int.castRingHom ℚ).map_mulVec _ _)).symm
    rw [eq,mulVec_smul,eq',Pi.smul_apply,e,Int.cast_zero,smul_zero]
  | zero => rw [mulVec_zero]; rfl
  | add y z _ _ hy hz => rw [mulVec_add,Pi.add_apply,hy,hz,add_zero]
  | smul r y _ hy => rw [mulVec_smul,Pi.smul_apply,hy,smul_zero]

namespace Part

variable (a : Part S)

def cut {R : Type} [Zero R] (x : Fin n → R) := fun j ↦ if a.keep j then x j else 0

theorem same (sys : S.System) {i : Fin S.t} {j : Fin n} (hj : j ∈ S.part i) :
    a.keep j ↔ a.block i := by
  refine ⟨?_,fun h ↦ ⟨i,h,hj⟩⟩
  rintro ⟨l,hl,mem⟩
  obtain rfl : l = i := Classical.byContradiction fun ne ↦ disjoint_left.mp (sys.1.2.1 ne) mem hj
  exact hl

def piece : TUBlocks n :=
  { S with
    P := Matrix.of fun i j ↦ if a.keep j then S.P i j else 0
    Λ := fun i ↦ if a.block i then S.Λ i else ⟨true, fun _ ↦ none⟩ }

private theorem system (sys : S.System) : a.piece.System := by
  refine ⟨sys.1,sys.2.1,fun i ↦ ?_,?_⟩
  · change Fin S.t at i
    simp only [piece]
    split
    · exact sys.2.2.1 i
    · rfl
  intro i z hz
  change Fin S.t at i
  by_cases hi : a.block i
  · have h : a.piece.coupling i = S.coupling i := by
      ext k j
      exact ite_eq_left ((a.same sys (i := i) (j := j.val) j.property).mpr hi)
    rw [h]
    have eq : a.piece.Λ i = S.Λ i := ite_eq_left hi
    rw [eq]
    exact sys.2.2.2 i z hz
  · left
    have h : a.piece.coupling i = 0 := by
      ext k j
      exact ite_eq_right (mt (a.same sys (i := i) (j := j.val) j.property).mp hi)
    rw [h,zero_mulVec]

private theorem localKernel (sys : S.System) {x : Fin n → ℚ} (hx : x ∈ kernel S.M)
    (i : Fin S.t) : (fun j : S.part i ↦ x j.val) ∈ kernel (S.block i) := by
  change overQ S.M *ᵥ x = 0 at hx
  change (overQ S.M).submatrix id Subtype.val *ᵥ (fun j : S.part i ↦ x j.val) = 0
  rw [← minorBoundOfSystem_aux_restrict]
  funext k
  obtain ⟨l,h⟩ := sys.1.2.2 k
  by_cases e : l = i
  · subst l
    rw [← hx]
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ S.part i
    · simp [minorBoundOfSystem_aux_pad,hj]
    · simp [overQ,h _ hj]
  simp only [mulVec,dotProduct,Pi.zero_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ S.part i
  · simp [overQ,h _ (fun t ↦ disjoint_left.mp (sys.1.2.1 e) t hj)]
  simp [minorBoundOfSystem_aux_pad,hj]

private theorem splitRow (sys : S.System) (x : Fin n → ℚ) (v : Fin S.v) :
    (overQ S.P *ᵥ x) v = ∑ i, (overQ (S.coupling i) *ᵥ (fun j ↦ x j.val)) v := by
  have all : univ.biUnion S.part = univ := by
    ext j
    simpa using sys.2.1 j
  unfold mulVec dotProduct
  conv => lhs; rw [← all,sum_biUnion (fun i _ j _ ↦ sys.1.2.1 (i := i) (j := j))]
  refine sum_congr rfl fun i _ ↦ ?_
  exact (sum_attach (S.part i) fun j ↦ overQ S.P v j * x j).symm

private theorem select (sys : S.System) {x : Fin n → ℚ} (hx : x ∈ kernel S.M) (v : Fin S.v) :
    (overQ S.P *ᵥ a.cut x) v = if a.site v then (overQ S.P *ᵥ x) v else 0 := by
  rw [splitRow sys,splitRow sys,← (Finset.sum_const_zero (s := (univ : Finset (Fin S.t))) (M := ℚ)),← Finset.sum_ite_irrel]
  refine sum_congr rfl fun i _ ↦ ?_
  have z (h : ¬ (a.block i ↔ a.site v)) :
      (overQ (S.coupling i) *ᵥ (fun j ↦ x j.val)) v = 0 := by
    apply off sys i v _ _ (localKernel sys hx i)
    cases e : (S.Λ i).sign v with
    | none => rfl
    | some b => exact (h (a.agree i v b e)).elim
  by_cases h : a.block i
  · have e : (fun j : S.part i ↦ a.cut x j.val) = fun j ↦ x j.val := by
      ext j; exact ite_eq_left ((a.same sys j.property).mpr h)
    rw [e]
    split
    · rfl
    next hv => exact z (by simp [hv,h])
  have e : (fun j : S.part i ↦ a.cut x j.val) = 0 := by
    ext j; exact ite_eq_right (mt (a.same sys j.property).mp h)
  rw [e,mulVec_zero]
  split
  next hv => exact (z (by simp [hv,h])).symm
  rfl

private theorem privateCut (sys : S.System) {x : Fin n → ℚ} (hx : x ∈ kernel S.M) :
    a.cut x ∈ kernel S.M := by
  change overQ S.M *ᵥ x = 0 at hx
  change overQ S.M *ᵥ a.cut x = 0
  funext k
  obtain ⟨i,h⟩ := sys.1.2.2 k
  by_cases sel : a.block i
  · rw [← hx]
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ S.part i
    · simp [cut,(a.same sys hj).mpr sel]
    · simp [overQ,h _ hj]
  simp only [mulVec,dotProduct,Pi.zero_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ S.part i
  · simp [cut,a.same sys hj,sel]
  · simp [overQ,h _ hj]

private theorem couplingCut (x : Fin n → ℚ) :
    overQ a.piece.P *ᵥ x = overQ S.P *ᵥ a.cut x := by
  funext i
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  change ((if a.keep j then S.P i j else 0 : ℤ) : ℚ) * x j = (S.P i j : ℚ) * a.cut x j
  by_cases sel : a.keep j <;> simp [cut,sel]

private theorem twice {R : Type} [Zero R] (x : Fin n → R) : a.cut (a.cut x) = a.cut x := by
  funext j; by_cases sel : a.keep j <;> simp [cut,sel]

private theorem dot (x y : Fin n → ℚ) : x ⬝ᵥ a.cut y = a.cut x ⬝ᵥ y := by
  simp only [dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases sel : a.keep j <;> simp [cut,sel]

private theorem equations (T : TUBlocks n) (x : Fin n → ℚ) :
    x ∈ T.space true ↔ x ∈ kernel T.M ∧ overQ T.P *ᵥ x = 0 := by
  change x ∈ kernel (T.M.fromRows T.P) ↔ _
  simp only [kernel,LinearMap.mem_ker,mulVecLin_apply,overQ,fromRows_map,fromRows_mulVec]
  constructor
  · exact fun e ↦ ⟨funext fun i ↦ congrFun e (.inl i),funext fun i ↦ congrFun e (.inr i)⟩
  rintro ⟨h,g⟩
  rw [h,g]
  ext (i|i) <;> rfl

private theorem kernelMap (sys : S.System) (x : Fin n → ℚ) :
    (x ∈ S.space true → a.cut x ∈ a.piece.space true) ∧
    (x ∈ a.piece.space true → a.cut x ∈ S.space true) := by
  simp only [equations,couplingCut,twice]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨a.privateCut sys h,?_⟩
    funext v
    rw [a.select sys h,g]
    simp; rfl
  rintro ⟨h,g⟩
  exact ⟨a.privateCut sys h,g⟩

private theorem orthogonal (T : TUBlocks n) : T.space false = dual (T.space true) := by
  change row (T.M.fromRows T.P) = dual (kernel (T.M.fromRows T.P))
  rw [← minorBoundOfSystem_aux_dual]
  exact (Binary.dual_dual _).symm

theorem project (sys : S.System) (b : Bool) (x : Fin n → ℚ) :
    (x ∈ S.space b → a.cut x ∈ a.piece.space b) ∧
    (x ∈ a.piece.space b → a.cut x ∈ S.space b) := by
  cases b
  · rw [orthogonal,orthogonal]
    constructor
    · intro h y hy
      exact (a.dot y x).trans (h _ ((a.kernelMap sys y).2 hy))
    intro h y hy
    exact (a.dot y x).trans (h _ ((a.kernelMap sys y).1 hy))
  exact a.kernelMap sys x

private theorem directSum {I : Type} [Fintype I] (f : I → Part S)
    (sys : S.System) (unique : ∀ k, ∃! i, (f i).block k) (b : Bool) (x : Fin n → ℚ) :
    x ∈ S.space b ↔ ∀ i, (f i).cut x ∈ (f i).piece.space b := by
  refine ⟨fun h i ↦ ((f i).project sys b x).1 h,fun h ↦ ?_⟩
  have eq : x = ∑ i, (f i).cut x := by
    funext j
    obtain ⟨k,hk⟩ := sys.2.1 j
    obtain ⟨i,hi,only⟩ := unique k
    rw [Finset.sum_apply,sum_eq_single i]
    · exact (ite_eq_left (((f i).same sys hk).mpr hi)).symm
    · intro l _ ne
      exact ite_eq_right (fun hl ↦ ne (only l (((f l).same sys hk).mp hl)))
    · simp
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  simpa only [twice] using ((f i).project sys b _).2 (h i)

private def link (e : a.piece.Link) : S.Link := ⟨e.source,e.u,e.w,e.a,e.b⟩

private theorem links (sys : S.System) (e : a.piece.Link) (h : a.piece.IsLink e) :
    S.IsLink (a.link e) ∧ a.site e.u ∧ a.site e.w := by
  obtain ⟨ne,h⟩ := h
  cases es : e.source with
  | inr j =>
    rw [es] at h
    obtain ⟨i,hj⟩ := sys.2.1 j
    exact (h.1 i hj).elim
  | inl i =>
    rw [es] at h
    change Fin S.t at i
    change (a.piece.Λ i).sign e.u = some e.a ∧ (a.piece.Λ i).sign e.w = some (-e.b) at h
    have ha : a.block i := by
      by_contra bad
      have eq : a.piece.Λ i = ⟨true,fun _ ↦ none⟩ := ite_eq_right bad
      rw [eq] at h
      cases h.1
    have eq : a.piece.Λ i = S.Λ i := ite_eq_left ha
    rw [eq] at h
    refine ⟨⟨ne,?_⟩,(a.agree _ _ _ h.1).mp ha,(a.agree _ _ _ h.2).mp ha⟩
    simp only [link,es]
    exact h

private def edge (sys : S.System) :
    {e : a.piece.Link // a.piece.IsLink e} ↪ {e : S.Link // S.IsLink e} where
  toFun e := ⟨_,(a.links sys _ e.property).1⟩
  inj' := by
    rintro ⟨⟨s,u,v,b,c⟩,h⟩ ⟨⟨s',u',v',b',c'⟩,h'⟩ eq
    have L := congrArg Subtype.val eq
    change (⟨s,u,v,b,c⟩ : S.Link) = ⟨s',u',v',b',c'⟩ at L
    cases L
    rfl

private def cycle (sys : S.System) (c : a.piece.linkGraph.Cycle) : S.linkGraph.Cycle :=
  ⟨c.length,c.positive,c.vertex,c.edge.trans (a.edge sys),c.follows⟩

private theorem packing (sys : S.System) {q : ℕ} (bound : ComponentPacking S.linkGraph q)
    (conn : ∀ u v, a.site u → a.site v → reach S u v) :
    a.piece.linkGraph.PackingAtMost q := by
  rintro ⟨C,neg,sep⟩
  have inside (i) (j : Fin (C i).length) : a.site ((C i).vertex j) := by
    obtain ⟨_,hu,hw⟩ := a.links sys _ ((C i).edge j).property
    rcases (C i).follows j with ⟨e,_⟩|⟨_,e⟩
    · exact e ▸ hu
    · exact e ▸ hw
  let j : Fin (C 0).length := ⟨0,(C 0).positive⟩
  exact bound _ ⟨fun i ↦ a.cycle sys (C i),fun i ↦
    ⟨neg i,fun k ↦ conn _ _ (inside 0 j) (inside i k)⟩,sep⟩

/-- In addition to one slot for each possible root, the last slot collects
the blocks without terminals. A non-root slot contributes only zeros. -/
theorem components (sys : S.System) {q : ℕ} (bound : ComponentPacking S.linkGraph q) :
    (∀ k, (component S k).piece.System ∧ (component S k).piece.linkGraph.PackingAtMost q) ∧
    ∀ (b : Bool) (x : Fin n → ℚ), x ∈ S.space b ↔
      ∀ k, (component S k).cut x ∈ (component S k).piece.space b := by
  constructor
  · intro k
    refine ⟨system _ sys,packing _ sys bound ?_⟩
    intro u v hu hv
    change some (root S u) = k at hu
    change some (root S v) = k at hv
    have h := root_mem (S := S) v
    rw [Option.some.inj (hv.trans hu.symm)] at h
    exact Relation.ReflTransGen.trans (reverse (root_mem u)) h
  apply directSum _ sys
  intro i
  exact ⟨key S i,rfl,fun j h ↦ Eq.symm h⟩

open Shared.Stable

def arcs (S : TUBlocks n) := univ.filter fun p : Fin S.v × Fin S.v ↦
  ∃ i, ((S.Λ i).sign p.1).isSome ∧ ((S.Λ i).sign p.2).isSome

theorem path (sys : S.System) (u v : Fin S.v) :
    CanReach (arcs S) u v ↔ reach S u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail w v _ e ih =>
      obtain ⟨i,a,b⟩ := (mem_filter.mp e).2
      obtain ⟨_,ha⟩ := Option.isSome_iff_exists.mp a
      obtain ⟨_,hb⟩ := Option.isSome_iff_exists.mp b
      by_cases eq : w = v
      · exact eq ▸ ih
      obtain ⟨k,join,_⟩ := minorBoundOfSystem_aux_pair ha hb eq
      exact Relation.ReflTransGen.tail ih ⟨k,join⟩
  intro h
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨⟨k,ok⟩,join⟩ := e
    refine Relation.ReflTransGen.tail ih (mem_filter.mpr ⟨mem_univ _,?_⟩)
    obtain ⟨_,ok⟩ := ok
    cases eq : k.source with
    | inr j =>
      rw [eq] at ok
      obtain ⟨i,h⟩ := sys.2.1 j
      exact (ok.1 i h).elim
    | inl i =>
      rw [eq] at ok
      change (S.Λ i).sign k.u = some k.a ∧ (S.Λ i).sign k.w = some (-k.b) at ok
      refine ⟨i,?_⟩
      rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [TUBlocks.linkGraph,ok.1,ok.2]

section

variable {Ω : Type 1} {E : Env Ω} {v : Ω → ℕ}
  {S : ∀ i, TUBlocks (v i)} {s : ∀ i, Fin (S i).v}

private theorem visitCode (size : SP E (fun i ↦ .idx (S i).v))
    (graph : SP E (fun i ↦ (S i).terminalMask)) (first : SP E (fun i ↦ .idx (s i).val)) :
    SP E (fun i ↦ .mask (visit (arcs (S i)) (s i) (S i).v)) := by
  let state := fun i k ↦ Value.mask (visit (arcs (S i)) (s i) k)
  have init : SP E (fun i ↦ state i 0) := by
    refine size.vec fun _ l j ↦ (j.eqFin (first.pull l)).iff fun i ↦ ?_
    simp [visit]
  have store : Storage E (fun i ↦ (S i).v) state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state,Value.mask,Value.words,Value.width]
    · exact (((size.idx_time.add size.idx_time).add (.const 1)).pull Sigma.fst)
    · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine size.fold init store fun D r _ seen ↦ ?_
  let A := fun i : Steps (fun i ↦ (S i).v) ↦ visit (arcs (S i.1)) (s i.1) i.2.val
  have old : SP D (fun i ↦ .mask (A i)) := seen
  refine (size.pull r).vec fun F l t ↦ ?_
  have prior := (old.pull l).get (i := fun i ↦ i.2) t
  have next := (size.pull (l.trans r)).any (E := F) (n := fun i ↦ (S i.1.1).v)
    (R := fun i u ↦ u ∈ A i.1 ∧ (u,i.2) ∈ arcs (S i.1.1)) ?_
  · exact (prior.disj next).iff fun i ↦ by
      simp only [visit,mem_filter,mem_univ,true_and,A]
  intro H a u
  refine ((old.pull (a.trans l)).get (i := fun i ↦ i.2) u).conj (Q := fun _ _ ↦ True) ?_
  have z := graph.pull (a.trans (l.trans r))
  refine (z.len.any (R := fun i j ↦ (((S i.1.1.1).Λ j).sign i.2).isSome = true ∧
    (((S i.1.1.1).Λ j).sign i.1.2).isSome = true) ?_).iff fun i ↦ ?_
  · intro G b j
    have row := (z.pull b).get (i := fun i ↦ i.2) j
    exact ((row.get (i := fun i ↦ i.1.2) (u.pull b)).holds).conj
      ((row.get (i := fun i ↦ i.1.1.2) (t.pull (b.trans a))).holds)
  simp [arcs]

theorem rootCode (sys : ∀ i, (S i).System)
    (size : SP E (fun i ↦ .idx (S i).v)) (graph : SP E (fun i ↦ (S i).terminalMask))
    (first : SP E (fun i ↦ .idx (s i).val)) :
    SP E (fun i ↦ .idx (root (S i) (s i)).val) := by
  have seen := visitCode (S := S) (s := s) size graph first
  refine size.selectIndex (R := fun i u ↦ reach (S i) u (s i)) (fun i ↦ ⟨_,.refl⟩)
    fun _ l j ↦ ?_
  refine ((seen.pull l).get (i := fun i ↦ i.2) j).iff fun i ↦ ?_
  refine (visitAll (Numbering.fin _) _ _ _).trans ?_
  rw [path (sys i.1)]
  exact ⟨reverse,reverse⟩

private theorem slot_iff {S : TUBlocks n} (k : Fin (S.v+1)) (i : Fin S.t) :
    (k.val = 0 ∧ (¬∃ u, ((S.Λ i).sign u).isSome = true) ∨
      ∃ u, ((S.Λ i).sign u).isSome = true ∧ (root S u).val+1 = k.val) ↔
    (slot S k).block i := by
  change _ ↔ key S i = finSuccEquiv _ k
  constructor
  · rintro (⟨h,empty⟩ | ⟨u,mem,f⟩)
    · rw [show k = 0 from Fin.ext h,key,dite_eq_right empty,finSuccEquiv_zero]
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp mem
    rw [key_eq ha,← show (root S u).succ = k from Fin.ext f,finSuccEquiv_succ]
  intro eq
  by_cases h : ∃ u, ((S.Λ i).sign u).isSome = true
  · obtain ⟨u,hu⟩ := h
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hu
    refine Or.inr ⟨u,hu,congrArg Fin.val ((finSuccEquiv _).injective
      (show finSuccEquiv _ (root S u).succ = _ from ?_))⟩
    rw [finSuccEquiv_succ,← key_eq ha,eq]
  rw [key,dite_eq_right h] at eq
  exact .inl ⟨congrArg Fin.val (show k = 0 from (finSuccEquiv _).injective
    (eq.symm.trans finSuccEquiv_zero.symm)),h⟩

variable {k : ∀ i, Fin ((S i).v+1)}

theorem flags (sys : ∀ i, (S i).System)
    (size : SP E (fun i ↦ .idx (S i).v)) (graph : SP E (fun i ↦ (S i).terminalMask))
    (index : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .vec (S i).t fun j ↦ .bit (decide ((slot (S i) (k i)).block j))) := by
  refine graph.len.vec fun D r j ↦ ?_
  have mask := (graph.pull r).get (i := fun i ↦ i.2) j
  have hit := mask.len.any (R := fun i u ↦ (((S i.1).Λ i.2).sign u).isSome = true)
    fun _ l u ↦ ((mask.pull l).get (i := fun i ↦ i.2) u).holds
  have belongs := mask.len.any (R := fun i u ↦ (((S i.1).Λ i.2).sign u).isSome = true ∧
    (root (S i.1) u).val+1 = (k i.1).val) ?_
  · exact ((((index.pull r).eq (Run.zero D)).conj hit.neg).disj belongs).iff
      fun i ↦ slot_iff (S := S i.1) (k i.1) i.2
  intro F l u
  have key := rootCode (E := F) (v := fun i ↦ v i.1.1) (S := fun i ↦ S i.1.1) (s := fun i ↦ i.2)
    (fun i ↦ sys i.1.1) (size.pull (l.trans r)) (graph.pull (l.trans r)) u
  exact ((mask.pull l).get (i := fun i ↦ i.2) u).holds.conj
    ((key.add (Run.const F 1)).eq (index.pull (l.trans r)))

theorem maskCode (sys : ∀ i, (S i).System)
    (graph : SP E (fun i ↦ (S i).terminalMask)) (input : SP E (fun i ↦ (S i).input))
    (index : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .vec (v i) fun j ↦ .bit (decide ((slot (S i) (k i)).keep j))) := by
  have selected := flags (S := S) (k := k) sys input.snd.snd.fst.len graph index
  have parts := input.snd.snd.snd
  refine input.fst.vec fun D r j ↦ ?_
  refine ((parts.len.pull r).any (R := fun i a ↦ (slot (S i.1) (k i.1)).block a ∧
    i.2 ∈ (S i.1).part a) ?_).iff fun _ ↦ Iff.rfl
  intro G l a
  exact ((selected.pull (l.trans r)).get (i := fun i ↦ i.2) a).conj
    (((parts.pull (l.trans r)).get (i := fun i ↦ i.2) a).fst.get (i := fun i ↦ i.1.2)
      (j.pull l))

private theorem systemCode (sys : ∀ i, (S i).System)
    (graph : SP E (fun i ↦ (S i).terminalMask)) (input : SP E (fun i ↦ (S i).input))
    (index : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ (slot (S i) (k i)).piece.input) := by
  have selected := flags (S := S) (k := k) sys input.snd.snd.fst.len graph index
  have keep := maskCode (S := S) (k := k) sys graph input index
  have mat := input.snd.snd.fst
  have parts := input.snd.snd.snd
  refine input.fst.both (input.snd.fst.both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_))
  · refine mat.len.vec fun _ l u ↦ ?_
    have row := (mat.pull l).get (i := fun i ↦ i.2) u
    refine row.len.vec fun G r j ↦ ?_
    have active := (keep.pull (r.trans l)).get (i := fun i ↦ i.2) j
    refine (active.ite ((row.pull r).get (i := fun i ↦ i.2) j) (Run.zeroQ G)).congr fun i ↦ ?_
    simp only [piece,Matrix.of_apply]
    split <;> simp
  refine parts.len.vec fun D l j ↦ ?_
  have record := (parts.pull l).get (i := fun i ↦ i.2) j
  have active := (selected.pull l).get (i := fun i ↦ i.2) j
  have empty := (Run.yes D).both (record.snd.snd.len.vec (x := fun _ _ ↦ .pair (.bit false) (.bit false)) fun G _ _ ↦
    (Run.no G).both (Run.no G))
  refine record.fst.both ((active.ite record.snd empty).congr fun i ↦ ?_)
  simp only [piece]
  split <;> rfl

end

def domain (B : Box n) (r : B.labels.G) : Box n where
  y₀ := ⟨a.cut B.y₀.num,B.y₀.den,B.y₀.pos⟩
  lower j := if a.keep j then B.lower j else some 0
  upper j := if a.keep j then B.upper j else some 0
  profit := B.profit
  labels := { B.labels with r := r }

variable {B : Box n} {b : Bool} {r : B.labels.G} {x : Fin n → ℤ}

private theorem pin (h : (a.domain B r).Feasible (a.piece.space b) x)
    (j : Fin n) (off : ¬a.keep j) : x j = 0 :=
  le_antisymm (h.2.1.2 j 0 (ite_eq_right off)) (h.2.1.1 j 0 (ite_eq_right off))

private theorem cutMem (sys : S.System) (h : B.Feasible (S.space b) x) :
    (a.domain B (label B.labels (a.cut x))).Feasible (a.piece.space b) (a.cut x) := by
  refine ⟨?_,⟨?_,?_⟩,rfl⟩
  · have eq : (fun j ↦ ((a.cut x) j : ℚ) - (a.domain B (label B.labels (a.cut x))).y₀.val j) =
        a.cut (fun j ↦ (x j : ℚ) - B.y₀.val j) := by
      funext j
      by_cases hj : a.keep j <;> simp [domain,cut,IP.Fractions.val,hj]
    rw [eq]
    exact (a.project sys _ _).1 h.1
  · intro j t ht
    by_cases hj : a.keep j
    · simpa [cut,hj] using h.2.1.1 j t (by simpa [domain,hj] using ht)
    simp [domain,hj] at ht
    simp [cut,hj,← ht]
  intro j t ht
  by_cases hj : a.keep j
  · simpa [cut,hj] using h.2.1.2 j t (by simpa [domain,hj] using ht)
  simp [domain,hj] at ht
  simp [cut,hj,← ht]

private theorem one (sys : S.System) (j : Fin n) : ∃! k, (slot S k).keep j := by
  obtain ⟨i,hi⟩ := sys.2.1 j
  refine ⟨(finSuccEquiv _).symm (key S i),((slot _ _).same sys hi).mpr ?_,fun k hk ↦ ?_⟩
  · exact ((finSuccEquiv _).apply_symm_apply _).symm
  exact (Equiv.eq_symm_apply _).mpr (((slot _ _).same sys hi).mp hk).symm

private theorem sumCut (sys : S.System) (x : Fin n → ℤ) : ∑ k, (slot S k).cut x = x := by
  funext j
  obtain ⟨k,hk,only⟩ := one sys j
  rw [Finset.sum_apply,sum_eq_single k]
  · exact ite_eq_left hk
  · exact fun l _ ne ↦ ite_eq_right fun hl ↦ ne (only l hl)
  simp

private theorem labelSum {I : Type} [Fintype I] (B : Box n) (x : I → Fin n → ℤ) :
    label B.labels (∑ i, x i) = ∑ i, label B.labels (x i) := by
  simp only [label,IP.evaluate,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem join (sys : S.System) {r : Fin (S.v+1) → B.labels.G}
    {y : Fin (S.v+1) → Fin n → ℤ}
    (ok : ∀ k, ((slot S k).domain B (r k)).Feasible ((slot S k).piece.space b) (y k))
    (target : ∑ k, r k = B.labels.r) : B.Feasible (S.space b) (∑ k, y k) := by
  have coord (j) (k) (hk : (slot S k).keep j) : (∑ l, y l) j = y k j := by
    obtain ⟨_,_,only⟩ := one sys j
    rw [Finset.sum_apply,sum_eq_single k]
    · exact fun l _ ne ↦ pin _ (ok l) j fun hl ↦ ne ((only l hl).trans (only k hk).symm)
    simp
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · apply (directSum (slot S) sys (fun i ↦
      ⟨(finSuccEquiv _).symm (key S i),((finSuccEquiv _).apply_symm_apply _).symm,
        fun j h ↦ (Equiv.eq_symm_apply _).mpr (Eq.symm h)⟩) b _).2
    intro k
    have h := (ok k).1
    refine Eq.mp (congrArg (fun f ↦ f ∈ (slot S k).piece.space b) ?_) h
    funext j
    by_cases hk : (slot S k).keep j
    · simp [domain,IP.Fractions.val,cut,hk,coord _ _ hk]
    simp [domain,IP.Fractions.val,cut,hk,pin _ (ok k) j hk]
  · intro j t ht
    obtain ⟨k,hk,_⟩ := one sys j
    rw [coord _ _ hk]
    exact (ok k).2.1.1 j t ((ite_eq_left hk).trans ht)
  · intro j t ht
    obtain ⟨k,hk,_⟩ := one sys j
    rw [coord _ _ hk]
    exact (ok k).2.1.2 j t ((ite_eq_left hk).trans ht)
  rw [labelSum,← target]
  exact sum_congr rfl fun k _ ↦ (ok k).2.2

/-- An improving direction returned at any attainable local label works
from every global feasible point, even if its local label is different. -/
private theorem extendRay (sys : S.System) {y w : Fin n → ℤ}
    (ray : (a.domain B r).Correct (a.piece.space b) (.unbounded y w))
    (h : B.Feasible (S.space b) x) : B.Improving (S.space b) x w := by
  have fixed (j) (off : ¬a.keep j) : w j = 0 := by
    have e := a.pin (ray.2.2.2.2 1) j off
    simpa [a.pin ray.1 j off] using e
  have mem : w ∈ lattice (S.space b) := by
    have e : a.cut (fun j ↦ (w j : ℚ)) = fun j ↦ (w j : ℚ) := by
      funext j
      by_cases hj : a.keep j <;> simp [cut,hj,fixed]
    change (fun j ↦ (w j : ℚ)) ∈ S.space b
    exact e ▸ (a.project sys b _).2 ray.2.1
  refine ⟨mem,ray.2.2.1,ray.2.2.2.1,fun t ↦ ⟨?_,⟨?_,?_⟩,?_⟩⟩
  · have step : t • w ∈ lattice (S.space b) := (lattice (S.space b)).nsmul_mem mem t
    have plus := (S.space b).add_mem h.1 (show (fun j ↦ ((t • w) j : ℚ)) ∈ _ from step)
    convert plus using 1
    funext j
    simp
    ring
  · intro j u hu
    have nonneg : 0 ≤ w j := by
      by_cases hj : a.keep j
      · have hn := fun t ↦ (ray.2.2.2.2 t).2.1.1 j u ((ite_eq_left hj).trans hu)
        by_contra! neg
        have := hn ((y j - u).toNat+1)
        simp at this
        have bound : 0 ≤ -w j - 1 := by omega
        nlinarith [le_max_left (y j - u) 0,mul_nonneg (le_max_right (y j - u) 0) bound]
      exact (fixed j hj).ge
    exact (h.2.1.1 j u hu).trans (le_add_of_nonneg_right (show 0 ≤ t • w j from
      nsmul_nonneg nonneg _))
  · intro j u hu
    have nonpos : w j ≤ 0 := by
      by_cases hj : a.keep j
      · have hn := fun t ↦ (ray.2.2.2.2 t).2.1.2 j u ((ite_eq_left hj).trans hu)
        by_contra! pos
        have := hn ((u - y j).toNat+1)
        simp at this
        have bound : 0 ≤ w j - 1 := by omega
        nlinarith [le_max_left (u - y j) 0,mul_nonneg (le_max_right (u - y j) 0) bound]
      exact (fixed j hj).le
    exact (add_le_of_nonpos_right (show t • w j ≤ 0 from nsmul_nonpos nonpos _)).trans
      (h.2.1.2 j u hu)
  have zero : label B.labels w = 0 := ray.2.2.2.1
  have add : label B.labels (x+t • w) = label B.labels x + t • label B.labels w := by
    simp only [label,IP.evaluate,Pi.add_apply,Pi.smul_apply,add_smul,sum_add_distrib,Finset.smul_sum]
    simp [mul_smul, ← natCast_zsmul]
  rw [add,zero,smul_zero,add_zero,h.2.2]

namespace Table

open Graphic

private structure Cell (n : ℕ) where
  hit : Bool
  ray : Bool
  x : Fin n → ℤ
  w : Fin n → ℤ

def view : IP.Answer n → Cell n
  | .infeasible => ⟨false,false,0,0⟩
  | .optimal x => ⟨true,false,x,0⟩
  | .unbounded x w => ⟨true,true,x,w⟩

def Cell.data (a : Cell n) := Value.pair (.bit a.hit)
  (.pair (.bit a.ray) (.pair (.integerVector a.x) (.integerVector a.w)))

private abbrev Answers (S : TUBlocks n) (B : Box n) :=
  Fin (S.v+1) → Fin B.labels.m → IP.Answer n

private def Solved (S : TUBlocks n) (b : Bool) (B : Box n) (T : Answers S B) :=
  ∀ j i, ((slot S j).domain B (B.labels.e i)).Correct ((slot S j).piece.space b) (T j i)

private def pool (S : TUBlocks n) (B : Box n) (T : Answers S B) :
    Pool B.labels.G (S.v+1) B.labels.m where
  allowed j i := (view (T j i)).hit
  label _ := B.labels.e
  price j i := -((B.profit ⬝ᵥ (view (T j i)).x : ℤ) : ℚ)

private def record (S : TUBlocks n) (B : Box n) (T : Answers S B) :=
  (pool S B T).records (S.v+1) B.labels.r

variable {T : Answers S B}

private def point (S : TUBlocks n) (B : Box n) (T : Answers S B)
    (f : Fin (S.v+1) → Fin B.labels.m) :=
  ∑ j, (view (T j (f j))).x

private theorem price {f : Fin (S.v+1) → Fin B.labels.m} :
    Plan.sum (pool S B T).price (some ∘ f) = -((B.profit ⬝ᵥ point S B T f : ℤ) : ℚ) := by
  simp [Plan.sum,pool,point,dotProduct_sum]

private theorem allowed (ok : Solved S b B T) {j i} (hit : (pool S B T).allowed j i) :
    ((slot S j).domain B (B.labels.e i)).Feasible ((slot S j).piece.space b)
      (view (T j i)).x := by
  have h := ok j i
  change (view (T j i)).hit = true at hit
  cases e : T j i <;> rw [e] at h hit
  · contradiction
  · exact h.1
  exact h.1

private def escapes (S : TUBlocks n) (B : Box n) (T : Answers S B) :=
  ∃ j i, (view (T j i)).ray = true

private theorem compare (ok : Solved S b B T) {j i}
    (mem : ((slot S j).domain B (B.labels.e i)).Feasible ((slot S j).piece.space b) x) :
    (pool S B T).allowed j i ∧ (¬ escapes S B T →
      B.profit ⬝ᵥ x ≤ B.profit ⬝ᵥ (view (T j i)).x) := by
  have h := ok j i
  change (view (T j i)).hit = true ∧ _
  cases e : T j i <;> rw [e] at h
  · exact (h x mem).elim
  · exact ⟨rfl,fun _ ↦ h.2 x mem⟩
  exact ⟨rfl,fun no ↦ (no ⟨j,i,by rw [e]; rfl⟩).elim⟩

private theorem lift (sys : S.System) (ok : Solved S b B T) (hx : B.Feasible (S.space b) x) :
    ∃ f : Fin (S.v+1) → Fin B.labels.m,
      (pool S B T).feasible (S.v+1) B.labels.r (some ∘ f) ∧
      (¬ escapes S B T → B.profit ⬝ᵥ x ≤ B.profit ⬝ᵥ point S B T f) := by
  let y := fun j ↦ (slot S j).cut x
  let f := fun j ↦ B.labels.e.symm (label B.labels (y j))
  have comp (j) := compare (T := T) (j := j) (i := f j) (x := y j) ok (by
    rw [show B.labels.e (f j) = _ from B.labels.e.apply_symm_apply _]
    exact cutMem _ sys hx)
  refine ⟨f,⟨Pool.Prefix.full_iff.mpr fun j ↦ ⟨_,rfl,(comp j).1⟩,?_⟩,fun no ↦ ?_⟩
  · simp only [Plan.sum,Function.comp_apply,Option.map_some,Option.getD_some,pool,f,
      Equiv.apply_symm_apply,← labelSum,y,sumCut sys,hx.2.2]
  have total := Finset.sum_le_sum (s := univ) fun j _ ↦ (comp j).2 no
  rw [← dotProduct_sum,← dotProduct_sum,show ∑ j, y j = x from sumCut sys x] at total
  exact total

private theorem escape (sys : S.System) (ok : Solved S b B T) (hx : B.Feasible (S.space b) x)
    {j i} (h : (view (T j i)).ray = true) :
    B.Improving (S.space b) x (view (T j i)).w := by
  have good := ok j i
  cases e : T j i <;> rw [e] at good h
  · contradiction
  · contradiction
  exact extendRay _ sys good hx

private theorem chosen (sys : S.System) (ok : Solved S b B T)
    {X : Plan (S.v+1) B.labels.m} (h : record S B T = some X) :
    ∃ f : Fin (S.v+1) → Fin B.labels.m, X = some ∘ f ∧
      B.Feasible (S.space b) (point S B T f) ∧
      (¬ escapes S B T → B.Correct (S.space b) (.optimal (point S B T f))) := by
  have best := (pool S B T).records_best (S.v+1) le_rfl B.labels.r
  rw [← record,h,Pool.Best] at best
  choose f match' hit using Pool.Prefix.full_iff.mp best.1.1
  have eq : X = some ∘ f := funext match'
  rw [eq] at best
  have good : B.Feasible (S.space b) (point S B T f) := by
    refine join sys (r := B.labels.e ∘ f) (fun j ↦ allowed ok (hit j)) ?_
    simpa [Plan.sum,pool] using best.1.2
  refine ⟨f,eq,good,fun no ↦ ⟨good,fun y hy ↦ ?_⟩⟩
  obtain ⟨u,feas,le⟩ := lift sys ok hy
  have price' := best.2 _ feas
  rw [price,price,neg_le_neg_iff] at price'
  exact (le no).trans (by exact_mod_cast price')

private theorem empty (sys : S.System) (ok : Solved S b B T)
    (h : record S B T = none) : B.Correct (S.space b) .infeasible := by
  have best := (pool S B T).records_best (S.v+1) le_rfl B.labels.r
  rw [← record,h,Pool.Best] at best
  intro y hy
  obtain ⟨f,feas,_⟩ := lift sys ok hy
  exact best _ feas

open private Value.residualProblem_aux_pool Value.residualProblem_aux_optionalPlan
  Value.residualProblem_aux_plan Value.residualProblem_aux_dataRec
  Run.residualProblem_aux_readRecord Run.residualProblem_aux_poolRecords
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

variable {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, TUBlocks (n i)}
  {B : ∀ i, Box (n i)} {T : ∀ i, Answers (S i) (B i)} {b : Ω → Bool}

theorem encode {A : ∀ i, IP.Answer (n i)} (length : SP E (fun i ↦ .idx (n i)))
    (arg : SP E (fun i ↦ .ipAnswer (A i))) :
    SP E (fun i ↦ (view (A i)).data) := by
  have shape i : ∃ v, Value.ipAnswer (A i) = .pair (.bit (view (A i)).hit) v ∧
      ((view (A i)).hit → ∃ w, v = .pair (.bit (view (A i)).ray) w ∧
        ((view (A i)).ray → w = .pair (.integerVector (view (A i)).x)
          (.integerVector (view (A i)).w)) ∧
        (¬(view (A i)).ray = true → w = .integerVector (view (A i)).x)) := by
    cases A i
    · exact ⟨_,rfl,by simp [view]⟩
    · exact ⟨_,rfl,fun _ ↦ ⟨_,rfl,by simp [view],fun _ ↦ rfl⟩⟩
    exact ⟨_,rfl,fun _ ↦ ⟨_,rfl,fun _ ↦ rfl,by simp [view]⟩⟩
  choose v hv good using shape
  have src := arg.congr hv
  refine src.fst.holds.branchOn ?_ ?_
  · intro D l
    choose w hw ray fin using fun i : {i // (view (A i)).hit = true} ↦ good i.1 i.2
    have inner := (src.snd.pull l).congr hw
    refine inner.fst.holds.branchOn ?_ ?_
    · intro _ r
      exact (src.fst.pull (r.trans l)).both ((inner.fst.pull r).both
        ((inner.snd.pull r).congr fun i ↦ ray i.1 i.2))
    intro _ r
    have x := (inner.snd.pull r).congr fun i ↦ fin i.1 i.2
    refine (src.fst.pull (r.trans l)).both ((inner.fst.pull r).both
      (x.both ((length.pull (r.trans l)).zeroHeights.congr ?_)))
    intro i
    have h := i.1.2
    have k := i.2
    cases eq : A i.1.1 <;> simp [eq,view] at h k ⊢
    rfl
  intro D l
  have z := (length.pull l).zeroHeights
  refine ((Run.no D).both ((Run.no D).both (z.both z))).congr fun i ↦ ?_
  have h := i.2
  cases eq : A i.1 <;> simp [eq,view] at h ⊢
  rfl

def data (S : TUBlocks m) (B : Box m) (T : Answers S B) :=
  Value.vec (S.v+1) fun j ↦ .vec B.labels.m fun i ↦ (view (T j i)).data

private theorem group {m : Ω → ℕ} {G : Ω → Type} [∀ i, AddCommGroup (G i)]
    {g : ∀ i, Fin (m i) ≃ G i} (ht : SP E (fun u ↦ .fixedTable (g u))) :
    SP E (fun u ↦ .group (g u)) := by
  let R := fun u i ↦ (g u).symm (g u i + g u i) = i
  have hex : ∀ u, ∃ i, R u i := fun u ↦ ⟨(g u).symm 0,by simp [R]⟩
  refine ((ht.len.selectIndex (R := R) hex ?_).both ht).congr ?_
  · intro D l hi
    have row := (ht.pull l).get (i := fun i ↦ i.2) hi
    exact (row.get (i := fun i ↦ i.2) hi).eqFin hi
  intro u
  have h : R u (pick (hex u)) := pick_spec _
  have h0 : g u (pick (hex u)) = 0 := by simpa [R,Equiv.symm_apply_eq] using h
  have hi : pick (hex u) = (g u).symm 0 := by rw [← h0,Equiv.symm_apply_apply]
  rw [hi]
  rfl

private theorem merge (labels : SP E (fun i ↦ (B i).labels.input))
    (profit : SP E (fun i ↦ .integerVector (B i).profit))
    (tab : SP E (fun i ↦ data (S i) (B i) (T i))) :
    SP E (fun i ↦ Value.residualProblem_aux_optionalPlan (record (S i) (B i) (T i))) := by
  have table := group (g := fun i ↦ (B i).labels.e) labels.fst
  have a : SP E (fun i ↦ Value.residualProblem_aux_pool (B i).labels.e (pool (S i) (B i) (T i))) := by
    refine labels.fst.len.both (tab.len.vec fun _ r j ↦ ?_)
    have row := (tab.pull r).get (i := fun i ↦ i.2) j
    refine row.len.vec fun _ l k ↦ ?_
    have cell := (row.pull l).get (i := fun i ↦ i.2) k
    have c := ((profit.pull (l.trans r)).dot cell.snd.snd.fst).negQ
    refine (cell.fst.both (k.both c)).congr fun i ↦ ?_
    simp [pool,Value.element,dotProduct]
  have out := Run.residualProblem_aux_poolRecords (g := fun i ↦ (B i).labels.e)
    (M := fun i ↦ pool (S i) (B i) (T i)) table a
  exact Run.residualProblem_aux_readRecord (a := fun i ↦ (B i).labels.r) out labels.snd.snd

private theorem recover {f : ∀ i, Fin ((S i).v+1) → Fin (B i).labels.m}
    (len : SP E (fun i ↦ .idx (n i)))
    (tab : SP E (fun i ↦ data (S i) (B i) (T i)))
    (plan : SP E (fun i ↦ Value.residualProblem_aux_plan (some ∘ f i))) :
    SP E (fun i ↦ .integerVector (point (S i) (B i) (T i) (f i))) := by
  refine len.vec fun _ r j ↦ ?_
  refine ((tab.len.pull r).sumQ (x := fun i k ↦
    ((view (T i.1 k (f i.1 k))).x i.2 : ℚ)) ?_).congr fun i ↦ ?_
  · intro _ l k
    have row := (tab.pull (l.trans r)).get (i := fun i ↦ i.2) k
    have sel := ((plan.pull (l.trans r)).get (i := fun i ↦ i.2) k).snd
    have x := (row.get (i := fun i ↦ f i.1.1 i.2) sel).snd.snd.fst
    exact x.get (i := fun i ↦ i.1.2) (j.pull l)
  simp [point,Finset.sum_apply]

private theorem anyRay (tab : SP E (fun i ↦ data (S i) (B i) (T i))) :
    SP E (fun i ↦ .bit (decide (escapes (S i) (B i) (T i)))) := by
  refine (tab.len.any (R := fun i j ↦ ∃ k, (view (T i j k)).ray = true) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have row := (tab.pull l).get (i := fun i ↦ i.2) j
  exact row.len.any fun _ r k ↦ ((row.pull r).get (i := fun i ↦ i.2) k).snd.fst.holds

private theorem rayCode (tab : SP E (fun i ↦ data (S i) (B i) (T i)))
    (h : ∀ i, escapes (S i) (B i) (T i)) :
    ∃ (j : ∀ i, Fin ((S i).v+1)) (k : ∀ i, Fin (B i).labels.m),
      SP E (fun i ↦ .integerVector (view (T i (j i) (k i))).w) ∧
      ∀ i, (view (T i (j i) (k i))).ray = true := by
  let P := fun i j ↦ ∃ k, (view (T i j k)).ray = true
  have a : ∀ i, ∃ j, P i j := h
  let j := fun i ↦ pick (a i)
  have b : ∀ i, ∃ k, (view (T i (j i) k)).ray = true := fun i ↦ pick_spec (a i)
  refine ⟨j,fun i ↦ pick (b i),?_,fun i ↦ pick_spec (b i)⟩
  have hj : SP E (fun i ↦ .idx (j i).val) := by
    refine tab.len.selectIndex a fun _ l j ↦ ?_
    have row := (tab.pull l).get (i := fun i ↦ i.2) j
    exact row.len.any fun _ r k ↦ ((row.pull r).get (i := fun i ↦ i.2) k).snd.fst.holds
  have row := tab.get (i := j) hj
  have hk := row.len.selectIndex b fun _ r k ↦ ((row.pull r).get (i := fun i ↦ i.2) k).snd.fst.holds
  exact (row.get (i := fun i ↦ pick (b i)) hk).snd.snd.snd

open boxOptimizationOnWholeSpace_aux_program

theorem compute {P : Ω → Value → Prop} {x : Ω → Value}
    (unit : Fast E (fun _ ↦ Seed.seed true)) (src : Fast E x)
    (body : ∀ D : Env Ω, SP D x → ∃ v, SP D v ∧ ∀ i, P i (v i)) :
    Solves E P := by
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,src.fit.1,src.fit.2⟩
  obtain ⟨v,h,ok⟩ := body D (Run.arg D)
  obtain ⟨p, a, he, ht, hw⟩ := Seed.Integral.simulated (h.integer (fun _ ↦ rfl))
  exact ⟨v,(unit.pair src).comp (fun i ↦ .code (he i))
    (fun i ↦ (Seed.Integral.noCalls (he i)).1) ht hw,ok⟩

theorem finish (sys : ∀ i, (S i).System)
    (ok : ∀ i, Solved (S i) (b i) (B i) (T i))
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (labels : Fast E (fun i ↦ (B i).labels.input))
    (profit : Fast E (fun i ↦ .integerVector (B i).profit))
    (tab : Fast E (fun i ↦ data (S i) (B i) (T i))) :
    Solves E (fun i ↦ Returns ((B i).Correct ((S i).space (b i)))) := by
  let R := fun i ↦ record (S i) (B i) (T i)
  let P := fun i ↦ (R i).isSome = true
  have out := Fast.sp unit ((labels.pair profit).pair tab) fun _ z ↦
    merge (S := S) (B := B) (T := T) z.fst.fst z.fst.snd z.snd
  have hit : Fast E (fun i ↦ .bit (decide (P i))) :=
    out.fst.congr fun _ ↦ by simp [P,R]
  refine Solves.branch hit ?_ ?_
  · choose X eq using fun i : Subtype P ↦ Option.isSome_iff_exists.mp (show (R i.1).isSome from i.2)
    choose f plan feas best using fun i : Subtype P ↦ chosen (sys i.1) (ok i.1) (eq i)
    have a := out.snd.on P
    have assignment : Fast (E.on P) (fun i ↦ Value.residualProblem_aux_plan (some ∘ f i)) := by
      refine a.congr fun i ↦ ?_
      change Value.residualProblem_aux_plan ((R i.1).getD _) = _
      rw [eq i,Option.getD_some,plan i]
    have result := Fast.sp (unit.on P) (((profit.on P).pair (tab.on P)).pair assignment)
      fun D z ↦ recover (E := D) (n := fun i ↦ n i.1) (S := fun i ↦ S i.1) (B := fun i ↦ B i.1)
        (T := fun i ↦ T i.1) (f := f) z.fst.fst.len z.fst.snd z.snd
    let Q := fun i : Subtype P ↦ escapes (S i.1) (B i.1) (T i.1)
    have unb := Fast.sp (unit.on P) (tab.on P) fun D z ↦
      anyRay (E := D) (n := fun i ↦ n i.1) (S := fun i ↦ S i.1) (B := fun i ↦ B i.1) (T := fun i ↦ T i.1) z
    refine Solves.branch (C := Q) unb ?_ ?_
    · refine compute ((unit.on P).on Q) (((tab.on P).on Q).pair (result.on Q)) fun D z ↦ ?_
      obtain ⟨j,k,w,hw⟩ := rayCode (E := D) (n := fun i ↦ n i.1.1) (S := fun i ↦ S i.1.1) (B := fun i ↦ B i.1.1)
        (T := fun i ↦ T i.1.1) z.fst (fun i ↦ i.2)
      refine ⟨_,(Run.yes D).both ((Run.yes D).both (z.snd.both w)),fun i ↦
        ⟨.unbounded _ _,rfl,feas i.1,escape (sys i.1.1) (ok i.1.1) (feas i.1) (hw i)⟩⟩
    exact ⟨_,Fast.sp ((unit.on P).on _) (result.on _) (fun D x ↦ (Run.yes D).both ((Run.no D).both x)),
      fun i ↦ ⟨.optimal _,rfl,best i.1 i.2⟩⟩
  have no := Fast.sp unit unit fun D _ ↦ Run.no D
  exact ⟨_,(no.pair no).on _,fun i ↦ ⟨.infeasible,rfl,empty (sys i.1) (ok i.1)
    (Option.not_isSome_iff_eq_none.mp i.2)⟩⟩

theorem domainCode {j : ∀ i, Fin ((S i).v+1)} {r : ∀ i, Fin (B i).labels.m}
    (src : SP E (fun i ↦ .pair (B i).boundMask (B i).input))
    (selected : SP E (fun i ↦ .vec (n i) fun k ↦ .bit (decide ((slot (S i) (j i)).keep k))))
    (index : SP E (fun i ↦ .idx (r i).val)) :
    let C := fun i ↦ (slot (S i) (j i)).domain (B i) ((B i).labels.e (r i))
    SP E (fun i ↦ .pair (C i).boundMask (C i).input) := by
  intro C
  have flag : SP E (fun i ↦ (C i).boundMask) := by
    refine selected.len.vec fun D l k ↦ ?_
    have test := (selected.pull l).get (i := fun i ↦ i.2) k
    refine (test.ite ((src.fst.pull l).get (i := fun i ↦ i.2) k)
      ((Run.yes D).both (Run.yes D))).congr fun i ↦ ?_
    simp only [C,domain]
    split <;> rfl
  have base := src.snd.fst
  have y : SP E (fun i ↦ .fractions (C i).y₀) := by
    refine (selected.len.vec ?_).both base.snd
    intro D l k
    have test := (selected.pull l).get (i := fun i ↦ i.2) k
    refine (test.ite ((base.fst.pull l).get (i := fun i ↦ i.2) k)
      (Run.zeroQ D)).congr fun i ↦ ?_
    simp only [C,domain,cut]
    split <;> simp
  have endpoint (v : ∀ i, Fin (n i) → Option ℤ)
      (h : SP E (fun i ↦ .vec (n i) fun k ↦ Box.endpoint (v i k))) :
      SP E (fun i ↦ .vec (n i) fun k ↦ Box.endpoint
        (if (slot (S i) (j i)).keep k then v i k else some 0)) := by
    refine selected.len.vec fun D l k ↦ ?_
    have test := (selected.pull l).get (i := fun i ↦ i.2) k
    refine (test.ite ((h.pull l).get (i := fun i ↦ i.2) k)
      ((Run.yes D).both (Run.zeroQ D))).congr fun i ↦ ?_
    split <;> simp [Box.endpoint]
  have tails := src.snd.snd
  have labels := tails.snd.snd.snd
  have target : SP E (fun i ↦ .groupIndex (B i).labels.e ((B i).labels.e (r i))) :=
    index.congr fun _ ↦ by simp [Value.groupIndex]
  exact flag.both (y.both ((endpoint _ tails.fst).both ((endpoint _ tails.snd.fst).both
    (tails.snd.snd.fst.both (labels.fst.both (labels.snd.fst.both target))))))

private def Packed (g q : ℕ) : Prop :=
  ∀ {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ} (S : ∀ i, TUBlocks (n i)) (b : Ω → Bool)
    (B : ∀ i, Box (n i)),
    (∀ i, (S i).System) → (∀ i, (S i).linkGraph.PackingAtMost q) →
    (∀ i, (B i).labels.m ≤ g) → Fast E (fun _ ↦ Seed.seed true) →
    Fast E (fun i ↦ (S i).input) → Fast E (fun i ↦ .bit (b i)) →
    Fast E (fun i ↦ .pair (B i).boundMask (B i).input) →
    Solves E (fun i ↦ Returns ((B i).Correct ((S i).space (b i))))

def Row (S : TUBlocks m) (b : Bool) (B : Box m) (j : Fin (S.v+1)) (out : Value) :=
  ∃ A : Fin B.labels.m → IP.Answer m, out = .vec B.labels.m (fun k ↦ (view (A k)).data) ∧
    ∀ k, ((slot S j).domain B (B.labels.e k)).Correct ((slot S j).piece.space b) (A k)

private theorem solveRow {q : ℕ} (pack : Packed g q) {j : ∀ i, Fin ((S i).v+1)}
    (sys : ∀ i, (S i).System) (bound : ∀ i, ComponentPacking (S i).linkGraph q)
    (groupSize : ∀ i, (B i).labels.m ≤ g)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (graph : Fast E (fun i ↦ (S i).terminalMask)) (input : Fast E (fun i ↦ (S i).input))
    (bit : Fast E (fun i ↦ .bit (b i)))
    (box : Fast E (fun i ↦ .pair (B i).boundMask (B i).input))
    (idx : Fast E (fun i ↦ .idx (j i).val)) :
    Solves E (fun i ↦ Row (S i) (b i) (B i) (j i)) := by
  let A := fun i ↦ slot (S i) (j i)
  have spec i : (A i).piece.System ∧ (A i).piece.linkGraph.PackingAtMost q :=
    (components (sys i) (bound i)).1 _
  have params := (graph.pair input).pair idx
  have data := Fast.sp unit params fun _ z ↦
    systemCode (S := S) (k := j) sys z.fst.fst z.fst.snd z.snd
  have mask := Fast.sp unit params fun _ z ↦
    maskCode (S := S) (k := j) sys z.fst.fst z.fst.snd z.snd
  have count := Fast.sp unit box.snd.snd.snd.snd.snd.fst fun _ z ↦ z.len
  have len := input.fst
  let entries (i) k := ((A i).domain (B i) ((B i).labels.e k)).Correct ((A i).piece.space (b i))
  suffices rows : ∃ v : ∀ i, Fin (B i).labels.m → Value,
      Fast E (fun i ↦ .vec (B i).labels.m (v i)) ∧
      ∀ i k, ∃ a, v i k = (view a).data ∧ entries i k a by
    obtain ⟨v,hv,h⟩ := rows
    choose a same ok using h
    exact ⟨_,hv,fun i ↦ ⟨a i,congrArg _ (funext (same i)),ok i⟩⟩
  refine Fast.tab (P := fun i k v ↦ ∃ a, v = (view a).data ∧ entries i k a) count ?_
  intro D l k
  have domain := Fast.sp (l unit) (((l box).pair (l mask)).pair k) fun G z ↦
    domainCode (E := G) (n := fun i ↦ n i.1) (S := fun i ↦ S i.1) (B := fun i ↦ B i.1) (j := fun i ↦ j i.1)
      (r := fun i ↦ i.2) z.fst.fst z.fst.snd z.snd
  obtain ⟨v,hv,h⟩ := pack (E := D) (fun i ↦ (A i.1).piece) (fun i ↦ b i.1)
    (fun i ↦ (A i.1).domain (B i.1) ((B i.1).labels.e i.2))
    (fun i ↦ (spec i.1).1) (fun i ↦ (spec i.1).2) (fun i ↦ groupSize i.1)
    (l unit) (l data) (l bit) domain
  choose a eq valid using h
  have code := Fast.sp (l unit) ((l len).pair (hv.congr eq)) fun _ z ↦
    encode (A := a) z.fst z.snd
  exact ⟨_,code,fun i ↦ ⟨a i,rfl,valid i⟩⟩

private theorem solve {q : ℕ} (pack : Packed g q)
    (sys : ∀ i, (S i).System) (bound : ∀ i, ComponentPacking (S i).linkGraph q)
    (groupSize : ∀ i, (B i).labels.m ≤ g)
    (input : Fast E (fun i ↦ start (wholeSpaceInput (S i) (b i) (B i)))) :
    Solves E (fun i ↦ Returns ((B i).Correct ((S i).space (b i)))) := by
  have system := input.snd.fst.snd
  have box := input.snd.snd.snd
  have count := Fast.sp input.fst system.snd.snd.fst fun D z ↦ z.len.add (Run.const D 1)
  obtain ⟨v,hv,h⟩ := count.tab (P := fun i ↦ Row (S i) (b i) (B i)) fun D l j ↦
    solveRow (E := D) (S := fun i ↦ S i.1) (B := fun i ↦ B i.1) (b := fun i ↦ b i.1)
      (j := fun i ↦ i.2) pack (fun i ↦ sys i.1) (fun i ↦ bound i.1) (fun i ↦ groupSize i.1)
      (l input.fst) (l input.snd.fst.fst) (l system) (l input.snd.snd.fst) (l box) j
  choose T same ok using h
  exact finish (S := S) (B := B) (T := T) (b := b) sys ok input.fst box.snd.snd.snd.snd.snd
    box.snd.snd.snd.snd.fst (hv.congr fun i ↦ congrArg _ (funext (same i)))

private structure Request (g q : ℕ) where
  n : ℕ
  S : TUBlocks n
  b : Bool
  B : Box n
  sys : S.System
  bound : ComponentPacking S.linkGraph q
  order : B.labels.m ≤ g

namespace Request

variable {g q : ℕ} (I : Request g q)

private def N := I.n + I.S.m + I.S.v + I.S.t

private def src := start (wholeSpaceInput I.S I.b I.B)

private theorem words : Time (@N g q) (fun i ↦ i.src.words) := by
  let size := @N g q
  have hn : Time size (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold size N; omega
  have hm : Time size (fun i ↦ i.S.m) := Small.base.mono fun i ↦ by unfold size N; omega
  have hv : Time size (fun i ↦ i.S.v) := Small.base.mono fun i ↦ by unfold size N; omega
  have ht : Time size (fun i ↦ i.S.t) := Small.base.mono fun i ↦ by unfold size N; omega
  have hg : Time size (fun i ↦ i.B.labels.m) := (Small.const g).mono fun i ↦ i.order
  have labels : Time size (fun i ↦ i.B.labels.input.words) := by
    refine WordCost.pair (WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_))
      (WordCost.pair (WordCost.vec hn ?_) ?_)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index hg
  have endpoint (x : ∀ i : Request g q, Fin i.n → Option ℤ) :
      Time size (fun i ↦ (Value.vec i.n fun j ↦ Box.endpoint (x i j)).words) := by
    refine WordCost.vec hn ((Small.const 3).mono fun j ↦ ?_)
    cases x j.1 j.2 <;> simp [Box.endpoint,Value.words]
  have box : Time size (fun i ↦ i.B.input.words) := WordCost.pair (WordCost.fractions hn)
    (WordCost.pair (endpoint _) (WordCost.pair (endpoint _)
      (WordCost.pair (WordCost.vec hn (.const 1)) labels)))
  have sys : Time size (fun i ↦ i.S.input.words) :=
    WordCost.pair (hn.add (.const 1))
      (WordCost.pair (WordCost.vec hm (WordCost.vec (hn.pull Sigma.fst) (.const 1)))
        (WordCost.pair (WordCost.vec hv (WordCost.vec (hn.pull Sigma.fst) (.const 1)))
          (WordCost.vec ht (WordCost.pair (WordCost.vec (hn.pull Sigma.fst) (.const 1))
            (WordCost.pair (.const 1) (WordCost.vec (hv.pull Sigma.fst) (.const 3)))))))
  exact WordCost.pair (.const 4) (WordCost.pair (WordCost.pair
    (WordCost.vec ht (WordCost.vec (hv.pull Sigma.fst) (.const 1))) sys)
      (WordCost.pair (.const 1) (WordCost.pair (WordCost.vec hn (.const 3)) box)))

open GroupConstrainedIP.Certificates in
theorem compile (pack : Packed g q) :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n) (b : Bool) (B : Box n),
      S.System → ComponentPacking S.linkGraph q → B.labels.m ≤ g →
      StrongRun program d e (n + S.m + S.v + S.t) (wholeSpaceInput S b B)
        (Returns (B.Correct (S.space b))) := by
  let D := make (@N g q) src words
  have input : Fast D src := Fast.arg D rfl
  obtain ⟨y,⟨p,a,exec,calls,time,e,bits⟩,ok⟩ :=
    solve (S := S) (B := B) (b := b) pack sys bound order input
  obtain ⟨d,t⟩ := time.bound
  refine ⟨p,d,e,?_⟩
  intro n S b B sys bound group
  let i : Request g q := ⟨n,S,b,B,sys,bound,group⟩
  exact ⟨a i,y i,exec i,calls i,t i,bits i i.src.width le_rfl,ok i⟩

end Request
end Table
end Part
end boxOptimizationOnWholeSpace_aux_parts

/-- Localization on one component uses the same narrowing procedure on both
presentations. The presentation is supplied after the row reduction. -/
private theorem boxOptimizationOnWholeSpace_aux_clip (g q : ℕ) (hg : 1 ≤ g) :
    ∃ (clip : Program) (d e : ℕ), ∀ {n r : ℕ} (S : TUBlocks n) (useKernel : Bool)
      (A : Presentation n r) (B : Box n),
      S.System → S.linkGraph.PackingAtMost q → A.Describes (S.space useKernel) → B.labels.m ≤ g →
        StrongRun clip d e (n + r) (B.problemInput A)
          (B.Narrowed (S.space useKernel) (2 * (n + g - 1) * 2^q)) := by
  obtain ⟨clip,d,e,run⟩ := narrowBoxes (2^q) g (Nat.succ_le_of_lt (by positivity)) hg
  refine ⟨clip,d,e,?_⟩
  intro n r S choice A B sys pack pres order
  obtain ⟨eq,le⟩ := minorBoundOfSystem q S sys pack
  have cap : μ (S.space choice) ≤ 2^q := by
    cases choice
    · exact eq.trans_le le
    · exact le
  have dim : finrank ℚ (S.space choice) ≤ n := by
    simpa using (S.space choice).finrank_le
  obtain ⟨cost,out,exec,calls,time,bits,res⟩ := run _ A B pres cap order
  refine ⟨cost,out,exec,calls,time,bits,?_⟩
  rcases res with bad|⟨l,u,tag,code,lu,hl,hu,size,rest⟩
  · exact Or.inl bad
  refine Or.inr ⟨l,u,tag,code,lu,hl,hu,fun i ↦ (size i).trans ?_,rest⟩
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

open SignedCycles Finset in
private theorem boxOptimizationOnWholeSpace_aux_components {q : ℕ} {S U : TUBlocks n}
    (bound : μ (row (S.M.fromRows S.P)) ≤ 2^q) (spec : MinorSet S U) :
    ComponentPacking U.linkGraph (q+1) := by
  let p := ∑ C ∈ components U, exponent U C
  have mem : 2 ^ p ∈ spectrum (row (S.M.fromRows S.P)) := by
    change 2 ^ p ∈ spectrum (S.space false)
    rw [spec.1]
    exact ⟨p,le_rfl,rfl⟩
  have le : 2 ^ p ≤ μ (row (S.M.fromRows S.P)) :=
    le_csSup (Shared.Cap.spectrum_finite _).bddAbove mem
  have pq : p ≤ q := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le.trans bound)
  rintro v ⟨cycles,inside,pair⟩
  let C := univ.filter (Relation.ReflTransGen (fun u w ↦ ∃ e, U.linkGraph.Joins e u w) v)
  have hc : C ∈ components U := mem_image.mpr ⟨v,mem_univ _,rfl⟩
  have sum : exponent U C ≤ p := single_le_sum (fun _ _ ↦ Nat.zero_le _) hc
  have many : q + 1 + 1 ≤ packing U C := by
    apply le_csSup
    · refine ⟨U.v,?_⟩
      rintro k ⟨Z,_,sep⟩
      let z := fun i ↦ (Z i).vertex ⟨0,(Z i).positive⟩
      have inj : Function.Injective z := by
        intro i j eq
        by_contra ne
        exact Set.disjoint_left.mp (sep ne) (Set.mem_range_self ⟨0,(Z i).positive⟩)
          ⟨⟨0,(Z j).positive⟩,eq.symm⟩
      simpa using Fintype.card_le_of_injective z inj
    · refine ⟨cycles,fun i ↦ ⟨(inside i).1,?_⟩,pair⟩
      rintro _ ⟨j,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,(inside i).2 j⟩
  have loss : packing U C - 1 ≤ exponent U C := by
    simp only [exponent]
    split <;> omega
  omega

open SignedCycles in
private theorem boxOptimizationOnWholeSpace_aux_three (q : ℕ) :
    ∃ (reduce : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n),
      S.System → S.linkGraph.PackingAtMost q →
      BitRun reduce d e (n + S.m + S.v + S.t)
        (.pair (.idx n) (.pair (.integerMatrix S.M) (.pair (.integerMatrix S.P)
          (.vec S.t fun i ↦ .mask (S.part i))))) fun out ↦
        ∃ (U : TUBlocks n) (D : ∀ i, Description U i),
          out = .pair U.input (.vec U.t fun i ↦ (D i).output) ∧ System U ∧
          (∀ b, U.space b = S.space b) ∧ Charts U D ∧ ComponentPacking U.linkGraph (q+1) := by
  obtain ⟨reduce,d,e,run⟩ := threeTerminalsAndTheMinorSet
  refine ⟨reduce,d,e,?_⟩
  intro n S sys pack
  have result := run S ⟨sys.1,sys.2.1,sys.2.2.2⟩
  obtain ⟨same,cap⟩ := minorBoundOfSystem q S sys pack
  obtain ⟨U,D,⟨cost,out,exec,calls,time,bits,eq⟩,hs,_,rowEq,kerEq,charts,spec⟩ := result
  exact ⟨cost,out,exec,calls,time,bits,U,D,eq,hs,(by rintro (_|_); exact rowEq; exact kerEq),
    charts,boxOptimizationOnWholeSpace_aux_components (same.trans_le cap) spec⟩

namespace boxOptimizationOnWholeSpace_aux_reduction

open Shared GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program
  boxOptimizationOnWholeSpace_aux_parts Finset

private def A (S : TUBlocks n) := stack S.M S.P

private def r (S : TUBlocks n) := (overQ (A S)).rank

private def rows (S : TUBlocks n) : Fin (r S) → Fin (S.m+S.v) :=
  IP.Greedy.order (overQ (A S)) ∅ rfl

private def reduced (S : TUBlocks n) := (A S).submatrix (rows S) id

private def present (S : TUBlocks n) (b : Bool) : Presentation n (r S) :=
  if b then .equations (reduced S) else .basis (reduced S)ᵀ

private theorem describes (S : TUBlocks n) (b : Bool) :
    (present S b).Describes (S.space b) := by
  let f : Fin (S.m + S.v) ≃ Fin S.m ⊕ Fin S.v := finSumFinEquiv.symm
  have eq : A S = (S.M.fromRows S.P).submatrix f id := by
    ext i j
    obtain ⟨i,rfl⟩ := f.symm.surjective i
    rw [submatrix_apply,Equiv.apply_symm_apply]
    cases i <;> simp [A,f]
  have li : LinearIndependent ℚ (overQ (reduced S)).row :=
    (IP.Greedy.order_spec (overQ (A S)) ∅ rfl).2
  have rowEq : row (reduced S) = row (S.M.fromRows S.P) := by
    trans row (A S)
    · apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_mono
        exact fun _ ⟨i,h⟩ ↦ ⟨rows S i,h⟩
      unfold row
      rw [finrank_span_eq_card li,Fintype.card_fin,← rank_eq_finrank_span_row]
      exact le_rfl
    rw [eq]
    exact congrArg (Submodule.span ℚ)
      (f.surjective.range_comp (overQ (S.M.fromRows S.P)).row)
  cases b
  · change IntegralBasis (reduced S)ᵀ (row (S.M.fromRows S.P))
    exact ⟨li,rowEq⟩
  change kernel (reduced S) = kernel (S.M.fromRows S.P)
  have ker : dual (row (reduced S)) = kernel (reduced S) := Cap.dual_rowSpace _
  rw [← ker,rowEq,minorBoundOfSystem_aux_dual]

variable {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, TUBlocks (n i)}
  {b : Ω → Bool} {B : ∀ i, Box (n i)}

private theorem presentCode (unit : Fast E (fun _ ↦ Seed.seed true))
    (src : Fast E (fun i ↦ (S i).input)) (bit : Fast E (fun i ↦ .bit (b i))) :
    Fast E (fun i ↦ (present (S i) (b i)).input) := by
  have mat : Fast E (fun i ↦ .mat (overQ (A (S i)))) :=
    Fast.sp unit src fun _ a ↦ stackProgram a.snd.fst a.snd.snd.fst
  have idx : Fast E (fun i ↦ .indices fun j ↦ (rows (S i) j).val) :=
    Fast.sp unit mat fun _ d ↦ d.greedyOrder d.len.empty (fun _ ↦ rfl)
  have thin : Fast E (fun i ↦ .integerMatrix (reduced (S i))) :=
    Fast.sp unit (mat.pair idx) fun _ d ↦ d.fst.pickRows (R := fun i ↦ rows (S i)) d.snd
  have len := Fast.sp unit idx fun _ z ↦ z.len
  have trans := Fast.sp unit (thin.pair src.fst) fun _ z ↦
    GroupConstrainedIP.Intervals.transposeCode z.fst z.snd
  have flag := Fast.sp unit bit fun _ z ↦ z.not
  refine Fast.branch (C := fun i ↦ b i = true) (bit.congr fun _ ↦ by simp) ?_ ?_
  · exact (flag.pair (len.pair thin)).on _ |>.congr fun i ↦ by
      simp [present,i.property,Presentation.input]
  exact (flag.pair (len.pair trans)).on _ |>.congr fun i ↦ by
    simp [present,Bool.eq_false_iff.mpr i.property,Presentation.input]

private theorem clip {q : ℕ} (hg : 1 ≤ g) (sys : ∀ i, (S i).System)
    (pack : ∀ i, (S i).linkGraph.PackingAtMost q) (order : ∀ i, (B i).labels.m ≤ g)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (src : Fast E (fun i ↦ (S i).input))
    (bit : Fast E (fun i ↦ .bit (b i)))
    (box : Fast E (fun i ↦ .pair (B i).boundMask (B i).input)) :
    Solves E (fun i ↦ (B i).Narrowed ((S i).space (b i)) (2*(n i+g-1)*2^q)) := by
  obtain ⟨p,d,e,run⟩ := boxOptimizationOnWholeSpace_aux_clip g q hg
  have pre := presentCode (S := S) (b := b) unit src bit
  have time : Time E.N (fun i ↦ n i + r (S i)) := by
    refine (src.fst.fit.1.add pre.fit.1).mono fun i ↦ ?_
    cases e : b i <;> simp [present,e,Presentation.input,Value.words] <;> omega
  exact (unit.pair (pre.pair box)).call time fun i ↦
    run (S i) (b i) _ (B i) (sys i) (pack i) (describes _ _) (order i)

namespace Normal

open SignedCycles minorBoundOfSystem_aux_Proof
open threeTerminalsAndTheMinorSet_aux_normal threeTerminalsAndTheMinorSet_aux_erase
  threeTerminalsAndTheMinorSet_aux_code terminalDifferencesInConnectedBlocks_aux_basis

variable {n : ℕ} {S : TUBlocks n}

private def trim (S : TUBlocks n) := { S with P := threeTerminalsAndTheMinorSet_aux_normal.residual S.M S.P }

private theorem basic (sys : S.System) : SignedCycles.System S :=
  ⟨sys.1,sys.2.1,sys.2.2.2⟩

private theorem preserves (sys : S.System) (x : Fin n → ℚ) (hx : x ∈ kernel S.M) :
    overQ (trim S).P *ᵥ x = overQ S.P *ᵥ x :=
  threeTerminalsAndTheMinorSet_aux_normal.reads S.M S.P x (by rw [threeTerminalsAndTheMinorSet_aux_normal.equal_kernel _ (threeTerminalsAndTheMinorSet_aux_normal.private_tu (basic sys))]; exact hx)

private theorem same (sys : S.System) (b : Bool) : (trim S).space b = S.space b := by
  have eq : (trim S).space true = S.space true := by
    ext x
    rw [Part.equations,Part.equations]
    exact and_congr_right fun h ↦ by rw [preserves sys _ h]; exact Iff.rfl
  cases b
  · rw [Part.orthogonal,Part.orthogonal,eq]
  exact eq

private theorem system (sys : S.System) : (trim S).System := by
  refine ⟨sys.1,sys.2.1,sys.2.2.1,fun i z hz ↦ ?_⟩
  let w := minorBoundOfSystem_aux_pad (S.part i) z
  have ker : (S.block i) *ᵥ z = 0 := by
    funext j
    apply Int.cast_injective (α := ℚ)
    simpa [overQ,mulVec,dotProduct] using congrFun (show overQ (S.block i) *ᵥ
      (fun k ↦ (z k : ℚ)) = 0 from hz.2.1) j
  have kw : S.M *ᵥ w = 0 := (minorBoundOfSystem_aux_restrict _ _ _).trans ker
  have eq : (trim S).coupling i *ᵥ z = S.coupling i *ᵥ z := by
    have h : (fun j ↦ (w j : ℚ)) ∈ kernel S.M := by
      change overQ S.M *ᵥ _ = 0
      funext j
      exact ((Int.castRingHom ℚ).map_mulVec S.M w j).symm.trans
        (by simp [kw])
    have e : (trim S).P *ᵥ w = S.P *ᵥ w := by
      funext j
      apply Int.cast_injective (α := ℚ)
      exact ((Int.castRingHom ℚ).map_mulVec _ w j).trans
        ((congrFun (preserves sys _ h) j).trans ((Int.castRingHom ℚ).map_mulVec _ w j).symm)
    exact (minorBoundOfSystem_aux_restrict (trim S).P (S.part i) z).symm.trans
      (e.trans (minorBoundOfSystem_aux_restrict _ _ _))
  rw [eq]
  exact sys.2.2.2 i z hz

private def link (e : (trim S).Link) : S.Link := ⟨e.source,e.u,e.w,e.a,e.b⟩

private def edge (sys : S.System) :
    {e : (trim S).Link // (trim S).IsLink e} ↪ {e : S.Link // S.IsLink e} where
  toFun e := ⟨link e.1,by
    obtain ⟨k,h,he⟩ := e
    refine ⟨h,?_⟩
    by_cases h0 : ∃ i, k.source = .inl i
    · obtain ⟨i,eq⟩ := h0
      rw [eq] at he
      simp only [link,eq]
      exact he
    · obtain ⟨j,eq⟩ : ∃ j, k.source = .inr j := by
        cases eq : k.source with
        | inl i => exact (h0 ⟨i,eq⟩).elim
        | inr j => exact ⟨j,rfl⟩
      rw [eq] at he
      obtain ⟨i,hi⟩ := sys.2.1 j
      exact (he.1 i hi).elim⟩
  inj' := by
    rintro ⟨⟨s,u,v,b,c⟩,h⟩ ⟨⟨s',u',v',b',c'⟩,h'⟩ eq
    have e := congrArg Subtype.val eq
    change (⟨s,u,v,b,c⟩ : S.Link) = ⟨s',u',v',b',c'⟩ at e
    cases e
    rfl

private theorem packing {q : ℕ} (sys : S.System) (bound : S.linkGraph.PackingAtMost q) :
    (trim S).linkGraph.PackingAtMost q := by
  rintro ⟨c,neg,sep⟩
  exact bound ⟨fun i ↦ ⟨(c i).length,(c i).positive,(c i).vertex,
    (c i).edge.trans (edge sys),(c i).follows⟩,neg,sep⟩

private theorem entry {v : ℕ} (D : threeTerminalsAndTheMinorSet_aux_normal.Split n v) (u : Fin v) (j : Fin n) :
    |threeTerminalsAndTheMinorSet_aux_normal.Split.P D u j| ≤ 2 := by
  let T := threeTerminalsAndTheMinorSet_aux_normal.Split.T D
  let P := threeTerminalsAndTheMinorSet_aux_normal.Split.P D
  let b := threeTerminalsAndTheMinorSet_aux_normal.Split.b D
  have zero (i) : P u (b i) = 0 := congrFun (congrArg (fun A ↦ A u) (threeTerminalsAndTheMinorSet_aux_normal.Split.zero D)) i
  by_cases hj : j ∈ Set.range b
  · obtain ⟨i,rfl⟩ := hj
    change |P u (b i)| ≤ 2
    simp [zero]
  let z := terminalDifferencesInConnectedBlocks_aux_basis.fund T b j
  have hz := terminalDifferencesInConnectedBlocks_aux_basis.fund_circuit (threeTerminalsAndTheMinorSet_aux_normal.Split.unit D) hj
  have nz : z j ≠ 0 := by simp [z,terminalDifferencesInConnectedBlocks_aux_basis.off hj]
  have eq : P u j = (P *ᵥ z) u := by
    apply Int.cast_injective (α := ℚ)
    have hr := terminalDifferencesInConnectedBlocks_aux_basis.read
      (T := T) (basis := b) (overQ P) j u
    refine Eq.trans ?_ (((Int.castRingHom ℚ).map_mulVec P z u).trans hr).symm
    simp [overQ,zero]
  have small (w) (hw : w ∈ (threeTerminalsAndTheMinorSet_aux_normal.Split.L D j).entries) : |w u| ≤ 1 := by
    rcases hw with ⟨_,rfl⟩|⟨v,s,_,rfl⟩
    · simp
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp [signedUnit] <;> split <;> decide
  change |P u j| ≤ 2
  rw [eq]
  rcases (threeTerminalsAndTheMinorSet_aux_normal.Split.ok D z hz j nz).1 with h|⟨x,hx,y,hy,h⟩
  · rw [h]; simp
  rw [h,Pi.sub_apply]
  exact (abs_sub _ _).trans (by have := small x hx; have := small y hy; omega)

private structure Raw where
  n : ℕ
  S : TUBlocks n
  sys : S.System

private def raw (S : TUBlocks n) :=
  Value.pair (.idx n) (.pair (.integerMatrix S.M) (.integerMatrix S.P))

private theorem program :
    ∃ (p : Program) (d e : ℕ), ∀ {n} (S : TUBlocks n), S.System →
      StrongRun p d e (raw S).words (raw S) fun out ↦ out = .integerMatrix (trim S).P := by
  let src := fun i : Raw ↦ raw i.S
  let D := make (fun i ↦ (src i).words) src Small.base
  have h : SP D src := Run.arg D
  have z := threeTerminalsAndTheMinorSet_aux_code.normalize
    (M := fun i : Raw ↦ i.S.M) (P := fun i ↦ i.S.P)
    (fun i ↦ threeTerminalsAndTheMinorSet_aux_normal.private_tu (basic i.sys))
    (fun i ↦ threeTerminalsAndTheMinorSet_aux_normal.coherent (basic i.sys) _ (threeTerminalsAndTheMinorSet_aux_erase.onPart i.S (basic i.sys))) h.fst h.snd.fst h.snd.snd
  have result : SP D (fun i ↦ .integerMatrix (trim i.S).P) := z.snd.snd.snd
  obtain ⟨p,a,he,ht,e,hw⟩ := Seed.Integral.simulated (result.integer (fun _ ↦ rfl))
  obtain ⟨d,t⟩ := ht.bound
  refine ⟨.code p,d,e,?_⟩
  intro n S sys
  let i : Raw := ⟨n,S,sys⟩
  exact ⟨a i,_,.code (he i),(Seed.Integral.noCalls (he i)).1,t i,
    hw i (start (raw S)).width (le_max_right ..),rfl⟩

private def data (S : TUBlocks n) :=
  Value.pair (.idx n) (.pair (.integerMatrix S.M) (.pair (.integerMatrix S.P)
    (.vec S.t fun i ↦ .mask (S.part i))))

private theorem flat {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (small : ∀ i j, |M i j| ≤ 2) : (Value.integerMatrix M).width ≤ 4 := by
  apply Finset.sup_le
  intro i _
  apply Finset.sup_le
  intro j _
  change RationalTape.ratSize ((M i j : ℤ) : ℚ) ≤ 4
  have h := small i j
  have lo : -2 ≤ M i j := (abs_le.mp h).1
  have hi : M i j ≤ 2 := (abs_le.mp h).2
  interval_cases M i j <;> decide

private theorem width (sys : S.System) : (start (data (trim S))).width ≤ 4 := by
  refine max_le (by decide) (max_le (Nat.zero_le _) (max_le (flat ?_)
    (max_le (flat ?_) ?_)))
  · intro i j
    change |S.M i j| ≤ 2
    obtain ⟨a,e⟩ := (threeTerminalsAndTheMinorSet_aux_normal.private_tu (basic sys)).apply i j
    rw [← e]
    cases a <;> decide
  · exact entry (threeTerminalsAndTheMinorSet_aux_erase.initial S (basic sys))
  exact Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ Nat.zero_le _

end Normal
open SignedCycles

private theorem three {q : ℕ} (sys : ∀ i, (S i).System)
    (pack : ∀ i, (S i).linkGraph.PackingAtMost q)
    (unit : Fast E (fun _ ↦ Seed.seed true)) (src : Fast E (fun i ↦ (S i).input)) :
    Solves E (fun i out ↦ ∃ (U : TUBlocks (n i)) (D : ∀ j, Description U j),
      out = .pair U.input (.vec U.t fun j ↦ (D j).output) ∧ System U ∧
      (∀ b, U.space b = (S i).space b) ∧ Charts U D ∧ ComponentPacking U.linkGraph (q+1)) := by
  obtain ⟨p,d,e,run⟩ := Normal.program
  have raw := src.fst.pair (src.snd.fst.pair src.snd.snd.fst)
  obtain ⟨v,hv,eq⟩ := (unit.pair raw).call raw.fit.1 fun i ↦ run (S i) (sys i)
  have masks := Fast.sp unit src.snd.snd.snd fun _ z ↦
    z.len.vec (x := fun i j ↦ .mask ((S i).part j)) fun _ l j ↦
      ((z.pull l).get (i := fun i ↦ i.2) j).fst
  have arg : Fast E (fun i ↦ start (Normal.data (Normal.trim (S i)))) :=
    unit.pair (src.fst.pair (src.snd.fst.pair ((hv.congr eq).pair masks)))
  let N := fun i ↦ n i + (S i).m + (S i).v + (S i).t
  have time : Time E.N N := by
    refine src.fit.1.mono fun i ↦ ?_
    simp only [N,TUBlocks.input,Value.words,Value.integerMatrix]
    omega
  obtain ⟨reduce,f,h,go⟩ := boxOptimizationOnWholeSpace_aux_three q
  choose a out exe calls work bits ok using fun i ↦ go _ (Normal.system (sys i))
    (Normal.packing (sys i) (pack i))
  have size : Time E.N (fun i ↦ N i + (start (Normal.data (Normal.trim (S i)))).width + 2) :=
    (time.add ((Small.const 4).mono fun i ↦ Normal.width (sys i))).add (.const 2)
  refine ⟨out,arg.comp exe calls ((size.pow f).mono work) ((size.of_time.pow h).mono bits),fun i ↦ ?_⟩
  obtain ⟨U,D,same,hs,spaces,charts,packed⟩ := ok i
  exact ⟨U,D,same,hs,fun b ↦ (spaces b).trans (Normal.same (sys i) b),charts,packed⟩

def Tables (g q : ℕ) : Prop :=
  ∀ {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ} (S : ∀ i, TUBlocks (n i))
    (D : ∀ i j, Description (S i) j) (b : Ω → Bool)
    (B : ∀ i, Box (n i)) (l u : ∀ i, Fin (n i) → ℤ),
    (∀ i, System (S i)) → (∀ i, Charts (S i) (D i)) →
    (∀ i, ComponentPacking (S i).linkGraph (q+1)) →
    (∀ i, (B i).labels.m ≤ g) → (∀ i, l i ≤ u i) →
    (∀ i j, u i j - l i j ≤ ((2*(n i+g-1)*2^q : ℕ) : ℤ)) →
    Fast E (fun _ ↦ Seed.seed true) →
    Fast E (fun i ↦ (S i).input) → Fast E (fun i ↦ .vec (S i).t fun j ↦ (D i j).output) →
    Fast E (fun i ↦ .bit (b i)) → Fast E (fun i ↦ (B i).input) →
    Fast E (fun i ↦ .integerVector (l i)) → Fast E (fun i ↦ .integerVector (u i)) →
    Solves E (fun i ↦ MaxReply {x | (finiteBox (B i) (l i) (u i)).Feasible
      ((S i).space (b i)) x} (B i).profit)

private def Survives {n : ℕ} (B : Box n) (L : RationalSpace (Fin n)) (W : ℕ)
    (v : Value) : Prop :=
  ∃ (l u : Fin n → ℤ) (reply : Value),
    v = .pair (.pair (.integerVector l) (.integerVector u)) reply ∧
    l ≤ u ∧ (∀ j, u j - l j ≤ (W : ℤ)) ∧
    let C := finiteBox B l u
    ((∃ y, C.Feasible L y) ↔ ∃ y, B.Feasible L y) ∧
    ((reply = .pair (.bit false) (.bit false) ∧
      ∀ x, C.Correct L (.optimal x) → B.Correct L (.optimal x)) ∨
     ∃ w, reply = .pair (.bit true) (.integerVector w) ∧
      ∀ x, C.Feasible L x → B.Correct L (.unbounded x w))

private theorem restore {L : ∀ i, RationalSpace (Fin (n i))} {v : Ω → Value}
    {W : Ω → ℕ} (unit : Fast E (fun _ ↦ Seed.seed true)) (raw : Fast E v)
    (h : ∀ i, Survives (B i) (L i) (W i) (v i))
    (solver : ∀ (l u : ∀ i, Fin (n i) → ℤ),
      (∀ i, l i ≤ u i) → (∀ i j, u i j - l i j ≤ (W i : ℤ)) →
      Fast E (fun i ↦ .integerVector (l i)) → Fast E (fun i ↦ .integerVector (u i)) →
      Solves E (fun i ↦ MaxReply {x | (finiteBox (B i) (l i) (u i)).Feasible (L i) x}
        (B i).profit)) :
    Solves E (fun i ↦ Returns ((B i).Correct (L i))) := by
  choose l u flag eq order width exists' cases' using h
  have args := raw.congr eq
  obtain ⟨out,hout,ok⟩ := solver l u order width args.fst.fst args.fst.snd
  let C := fun i ↦ finiteBox (B i) (l i) (u i)
  have yes := Fast.sp unit unit fun D _ ↦ Run.yes D
  have no := Fast.sp unit unit fun D _ ↦ Run.no D
  refine tagged (A := fun i v ↦ ∃ x, v = .integerVector x ∧ (C i).Correct (L i) (.optimal x))
    (B := fun i _ ↦ (B i).Correct (L i) .infeasible) hout ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨empty,e⟩|⟨x,hx,e,best⟩
    · refine .inr ⟨_,e,fun y hy ↦ ?_⟩
      obtain ⟨z,hz⟩ := (exists' i).mpr ⟨y,hy⟩
      exact (Set.eq_empty_iff_forall_notMem.mp empty) z hz
    exact .inl ⟨_,e,x,rfl,hx,best⟩
  · intro P z hz best
    choose x hx opt using best
    refine tagged
      (A := fun i v ↦ ∃ w, v = .integerVector w ∧
        (B i.1).Correct (L i.1) (.unbounded (x i) w))
      (B := fun i _ ↦ (B i.1).Correct (L i.1) (.optimal (x i)))
      (args.snd.on P) ?_ ?_ ?_
    · intro i
      rcases cases' i.1 with ⟨e,p⟩|⟨w,e,p⟩
      · exact .inr ⟨_,e,p _ (opt i)⟩
      exact .inl ⟨_,e,w,rfl,p _ (opt i).1⟩
    · intro R d hd dir
      choose w he improve using dir
      have one := (yes.on P).on R
      exact ⟨_,one.pair (one.pair (((hz.congr hx).on R).pair (hd.congr he))),
        fun i ↦ ⟨.unbounded _ _,rfl,improve i⟩⟩
    intro R _ _ sol
    exact ⟨_,((yes.on P).on R).pair (((no.on P).on R).pair ((hz.congr hx).on R)),
      fun i ↦ ⟨.optimal _,rfl,sol i⟩⟩
  intro P _ _ bad
  exact ⟨_,(no.pair no).on P,fun i ↦ ⟨.infeasible,rfl,bad i⟩⟩

theorem localized {q : ℕ} (hg : 1 ≤ g) (alg : Tables g q) : Part.Table.Packed g q := by
  intro Ω E n S b B sys pack order unit src bit box
  obtain ⟨v,hv,h⟩ := clip (B := B) (S := S) (b := b) hg sys pack order unit src bit box
  let W := fun i ↦ 2*(n i+g-1)*2^q
  refine tagged (A := fun i ↦ Survives (B i) ((S i).space (b i)) (W i))
    (B := fun i _ ↦ (B i).Correct ((S i).space (b i)) .infeasible) hv ?_ ?_ ?_
  · intro i
    rcases h i with ⟨e,no⟩|⟨l,u,flag,e,le,_,_,width,iff,save⟩
    · exact .inr ⟨_,e,no⟩
    refine .inl ⟨_,e,l,u,flag,rfl,le,width,iff,?_⟩
    rcases save with a|⟨w,eq,_,_,_,_,works⟩
    · exact .inl a
    exact .inr ⟨w,eq,works⟩
  · intro P z hz good
    refine restore (B := fun i ↦ B i.1) (L := fun i ↦ (S i.1).space (b i.1))
      (W := fun i ↦ W i.1) (unit.on P) hz good ?_
    intro l u le width lo hi
    obtain ⟨s,hs,ok⟩ := three (Ω := Subtype P) (S := fun i ↦ S i.1)
      (fun i ↦ sys i.1) (fun i ↦ pack i.1) (unit.on P) (src.on P)
    choose U D eq valid same charts packed using ok
    have data := hs.congr eq
    obtain ⟨y,hy,res⟩ := alg U D (fun i ↦ b i.1) (fun i ↦ B i.1) l u valid charts packed
      (fun i ↦ order i.1) le width (unit.on P) data.fst data.snd (bit.on P) (box.snd.on P) lo hi
    exact ⟨y,hy,fun i ↦ by simpa only [same] using res i⟩
  intro P _ _ bad
  have no := Fast.sp unit unit fun D _ ↦ Run.no D
  exact ⟨_,(no.pair no).on P,fun i ↦ ⟨.infeasible,rfl,bad i⟩⟩

end boxOptimizationOnWholeSpace_aux_reduction
end GroupOptimization.DeltaModularIP.StableBox
end

import GroupOptimization.DeltaModularIP.Shared.FlowPrivate.TU
import GroupOptimization.DeltaModularIP.Shared.PortChart.PortReaderCode
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmExceptions

/-! # Regular pricing with redundant equations and a consistency check -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

open IP TrimodularIP.Margin Certificates Polyhedra
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin
open private transfer from GroupOptimization.DeltaModularIP.Shared.PortChart.PortReaderCode

namespace Query

variable {g : ℕ} {J : Base}

private def basis (J : Base) : Base :=
  ⟨J.n, (overQ J.T).rank, independent J.T, J.f ∘ Greedy.order (overQ J.T) ∅ rfl,
    J.L, J.extra⟩

private theorem ready (tu : J.T.IsTotallyUnimodular) (ord : J.L.m ≤ g) :
    (basis J).Ready regularDisplay 1 g := by
  have cap : Cap.rho (Cap.rowSpace (independent J.T)) ≤ 1 := by
    rw [(sameRows _).2]
    exact Cap.rho_le_iff.mpr (Binary.tu_lift tu).1
  exact ⟨(sameRows _).1,cap,ord,cap⟩

private theorem relax {I : Gain.Box J.n} {x : Fin J.n → ℤ} (h : J.feasible I x) :
    (basis J).feasible I x :=
  ⟨h.1,funext (fun i ↦ congrFun h.2.1 (Greedy.order (overQ J.T) ∅ rfl i)),h.2.2⟩

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base}
   {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}

private theorem basisCode (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ (basis (J i)).input (I i) (c i)) := by
  refine Binary.map arg.fst arg fun E v ↦ ?_
  have mat : SP E (fun i ↦ .mat (overQ (J i).T)) := v.snd.fst.fst
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have rhs : SP E (fun i ↦ .integerVector (basis (J i)).f) := by
    refine ids.len.vector fun _ l j ↦ ?_
    exact (v.snd.fst.snd.pull l).get (i := fun i ↦ Greedy.order (overQ (J i.1).T) ∅ rfl i.2)
      ((ids.pull l).get (i := fun i ↦ i.2) j)
  exact v.fst.both (((mat.pickRows ids).both rhs).both v.snd.snd)

theorem solve (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (tu : ∀ i, (J i).T.IsTotallyUnimodular) (ord : ∀ i, (J i).L.m ≤ g) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  have call : Procedure src (fun i ↦ (basis (J i)).optimal (I i) (c i)) := by
    obtain ⟨q,d,e,run⟩ := regularBase 1 g
    exact Procedure.pre ⟨q,d,e,fun i ↦ run _ (ready (tu i) (ord i)) (I i) (c i)⟩
      (basisCode (J := J) (I := I) (c := c) arg)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  refine StepCode.dispatch (Y := fun i ↦ Fin (J i).n → ℤ) (pack := fun _ ↦ Value.integerVector)
    call ?_ ?_
  · intro Ξ π x word hx
    have test := Duo.checkCode (J := fun i ↦ J (π i)) (I := fun i ↦ I (π i))
      (c := fun i ↦ c (π i)) (x := x) (arg.pull π) word
    refine Procedure.branch test ?_ ?_
    · refine (((yes.pull π).pair word).pull Subtype.val).result fun i ↦ ?_
      have ok := (hx i.val).1
      exact .inr ⟨x i.val,rfl,⟨ok.1,i.property,ok.2.2⟩,fun y hy ↦ (hx i.val).2 y (relax hy)⟩
    refine ((empty.pull π).pull Subtype.val).result fun i ↦ .inl ⟨rfl,?_⟩
    rintro ⟨y,hy⟩
    exact i.property ((transfer (H := (J (π i.val)).T) ((hx i.val).1.2.1.trans
      (relax hy).2.1.symm)).trans hy.2.1)
  intro Ξ π bad
  exact (empty.pull π).result fun i ↦ .inl ⟨rfl,fun ⟨y,h⟩ ↦ bad i ⟨y,relax h⟩⟩

end Query
end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # A regular pricing query with a prescribed trace and label -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

namespace Query

open IP TrimodularIP.Margin Certificates
open private appendCode from GroupOptimization.DeltaModularIP.Shared.PortSign.PortProgram

structure Reply (n : ℕ) where
  yes : Bool
  x : Fin n → ℤ

variable {n r p : ℕ}

def Reply.input (y : Reply n) : Value := .pair (.bit y.yes) (.integerVector y.x)

def rhs (q : Triple) (b : Fin r → ℤ) : Fin (r+3) → ℤ :=
  Fin.cons (q 0) (Fin.cons (q 1) (Fin.cons (q 2) b))

def ask (D : Board (Fin n) r) (b : Fin r → ℤ) (L : Labelling.{0} p) (γ : Fin n → L.G)
    (q : Triple) (a : L.G) : Base :=
  ⟨n,r+3,rows D,rhs q b,⟨L.m,L.G,L.add,L.e,γ,a⟩,.bit false⟩

def admits (D : Board (Fin n) r) (b : Fin r → ℤ) (I : Gain.Box n) {G : Type} [AddCommGroup G]
    (γ : Fin n → G) (q : Triple) (a : G) (x : Fin n → ℤ) :=
  I.Contains x ∧ D.T *ᵥ x = b ∧ trace D x = q ∧ Gain.label γ x = a

def Solved (D : Board (Fin n) r) (b : Fin r → ℤ) (I : Gain.Box n) {G : Type} [AddCommGroup G]
    (γ : Fin n → G) (c : Fin n → ℤ) (q : Triple) (a : G) (y : Reply n) :=
  (y.yes = true → admits D b I γ q a y.x) ∧
    ∀ x, admits D b I γ q a x → y.yes = true ∧ c ⬝ᵥ y.x ≤ c ⬝ᵥ x

theorem accepts {D : Board (Fin n) r} {b : Fin r → ℤ} {I : Gain.Box n}
    {L : Labelling.{0} p} {γ : Fin n → L.G} {q : Triple} {a : L.G} {x : Fin n → ℤ} :
    (ask D b L γ q a).feasible I x ↔ admits D b I γ q a x := by
  have eq : rows D *ᵥ x = rhs q b ↔ D.T *ᵥ x = b ∧ trace D x = q := by
    constructor
    · intro h
      refine ⟨funext fun i ↦ congrFun h i.succ.succ.succ,?_⟩
      ext j
      fin_cases j
      · exact congrFun h 0
      · change D.b ⬝ᵥ x - D.a ⬝ᵥ x = q 1
        rw [← sub_dotProduct]
        exact congrFun h (Fin.succ 0)
      · change -(D.b ⬝ᵥ x) = q 2
        rw [← neg_dotProduct]
        exact congrFun h (Fin.succ (Fin.succ 0))
    · rintro ⟨h,rfl⟩
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => exact sub_dotProduct D.b D.a x
        | succ i =>
          cases i using Fin.cases with
          | zero => exact neg_dotProduct _ _
          | succ i => exact congrFun h i
  change I.Contains x ∧ rows D *ᵥ x = rhs q b ∧ Gain.label γ x = a ↔ _
  rw [eq,admits,and_assoc]

section Machine

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {g : ℕ} {n r p : Ω → ℕ}
  {D : ∀ i, Board (Fin (n i)) (r i)} {b : ∀ i, Fin (r i) → ℤ}
  {I : ∀ i, Gain.Box (n i)} {c : ∀ i, Fin (n i) → ℤ}
  {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G}
  {q : Ω → Triple} {a : ∀ i, (L i).G}

theorem matCode (inD : SP E (fun i ↦ PortChart.boardData (D i))) :
    SP E (fun i ↦ .integerMatrix (rows (D i))) := by
  have first := inD.fst.snd.fst
  have second := inD.fst.snd.snd
  have third := negProgram (b := fun i ↦ (D i).b) second
  have middle : SP E (fun i ↦ .integerVector ((D i).b - (D i).a)) := by
    refine first.len.vector fun _ l j ↦ ?_
    exact (((second.pull l).entry j).subQ ((first.pull l).entry j)).congr fun i ↦ by simp
  exact appendCode (appendCode (appendCode inD.fst.fst third) middle) first

theorem rightCode (d : SP E (fun i ↦ .integerVector (b i)))
    (v : SP E (fun i ↦ .integerVector (q i))) :
    SP E (fun i ↦ .integerVector (rhs (q i) (b i))) := by
  have two := v.entry (j := fun _ ↦ 2) (Run.const E 2)
  have one := v.entry (j := fun _ ↦ 1) (Run.one E)
  have zero := v.entry (j := fun _ ↦ 0) (Run.zero E)
  refine (((d.prepend two).prepend one).prepend zero).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl

theorem one (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ PortChart.boardData (D i)))
    (right : Binary src (fun i ↦ .integerVector (b i)))
    (box : Binary src (fun i ↦ (I i).input))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .labels (L i).e (γ i)))
    (key : Binary src (fun i ↦ .integerVector (q i)))
    (mark : Binary src (fun i ↦ .groupIndex (L i).e (a i)))
    (valid : ∀ i, (D i).Valid) (ord : ∀ i, (L i).m ≤ g) :
    ∃ y : ∀ i, Reply (n i), Binary src (fun i ↦ (y i).input) ∧
      ∀ i, Solved (D i) (b i) (I i) (γ i) (c i) (q i) (a i) (y i) := by
  let J := fun i ↦ ask (D i) (b i) (L i) (γ i) (q i) (a i)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool seed.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
  have M := Binary.map seed mat (fun _ d ↦ matCode (D := D) d)
  have H := Binary.map seed (right.pair key) (fun _ d ↦ rightCode (b := b) (q := q) d.fst d.snd)
  have arg : Binary src (fun i ↦ (J i).input (I i) (c i)) :=
    seed.pair ((M.pair H).pair (no.pair ((lab.fst.pair (tags.pair mark)).pair (box.pair price))))
  have call := solve (J := J) (I := I) (c := c) (g := g) arg (fun i ↦ rows_tu (valid i)) ord
  have test (i x) : (J i).feasible (I i) x ↔ admits (D i) (b i) (I i) (γ i) (q i) (a i) x :=
    accepts (L := L i)
  have run : Procedure src (fun i v ↦ ∃ y, v = Reply.input y ∧
      Solved (D i) (b i) (I i) (γ i) (c i) (q i) (a i) y) := by
    refine StepCode.dispatch (Y := fun i ↦ Fin (n i) → ℤ) (pack := fun _ ↦ Value.integerVector)
      call ?_ ?_
    · intro Ξ π x word good
      exact ((yes.pull π).pair word).result fun i ↦
        ⟨⟨true,x i⟩,rfl,fun _ ↦ (test _ _).mp (good i).1,fun z hz ↦
          ⟨rfl,(good i).2 z ((test _ _).mpr hz)⟩⟩
    intro Ξ π bad
    exact ((no.pair price).pull π).result fun i ↦
      ⟨⟨false,c (π i)⟩,rfl,fun h ↦ (by cases h),fun z hz ↦ (bad i ⟨_,(test _ _).mpr hz⟩).elim⟩
  obtain ⟨_,prog,ok⟩ := Procedure.iff_binary.mp run
  choose y code cert using ok
  exact ⟨y,prog.congr code,cert⟩

end Machine
end Query
end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # All bounded trace and label guesses, retaining precisely the successful ones -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

namespace Query

open Finset Graphic.Grid Terrain.Sorted.Exc

variable {n r p : ℕ} {D : Board (Fin n) r} {I : Gain.Box n}

private theorem dotBound (v x : Fin n → ℤ) (small : ∀ i, |v i| ≤ 1) (box : I.Contains x) :
    |v ⬝ᵥ x| ≤ (n : ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℤ) := sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      have h : |x i| ≤ 1 := by
        rw [abs_le]
        have := box i
        have := I.bounds i
        omega
      exact (mul_le_mul (small i) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem bound (valid : D.Valid) {x} (box : I.Contains x) (j : Fin 3) :
    |FlowPrivate.trace D x j| ≤ (2 : ℤ) * n := by
  have tern (i : Fin (r+3)) (l) : |rows D i l| ≤ 1 := by
    obtain ⟨a,h⟩ := (rows_tu valid).apply i l
    rw [← h]
    cases a <;> decide
  have a := dotBound D.a x (tern 0) box
  have b' := dotBound (-D.b) x (tern (Fin.succ (Fin.succ 0))) box
  rw [neg_dotProduct,abs_neg] at b'
  fin_cases j
  · exact a.trans (by omega)
  · change |D.b ⬝ᵥ x - D.a ⬝ᵥ x| ≤ _
    exact (abs_sub _ _).trans (by omega)
  · change |-(D.b ⬝ᵥ x)| ≤ _
    rw [abs_neg]
    omega

variable {L : Labelling.{0} p} {b : Fin r → ℤ} {γ : Fin n → L.G} {c : Fin n → ℤ}

abbrev N (n m : ℕ) := width (2*n) m

theorem unique {B m : ℕ} {i j : Fin (width B m)}
    (h : heights B m i = heights B m j) (a : col i = col j) : i = j := by
  have co {x y : Fin (side B)} (e : coord B x = coord B y) : x = y := by
    unfold coord at e
    exact Fin.ext (by omega)
  have pair {s t : ℕ} {x y : Fin (s*t)} (e : row x = row y) (f : col x = col y) : x = y :=
    (finProdFinEquiv (m := s) (n := t)).symm.injective (Prod.ext e f)
  exact pair (pair (pair (co (congrFun h 0)) (co (congrFun h 1))) (co (congrFun h 2))) a

def Valid (D : Board (Fin n) r) (b : Fin r → ℤ) (I : Gain.Box n) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (c : Fin n → ℤ) (y : Fin (N n L.m) → Reply n) : Prop :=
  ∀ i, Solved D b I γ c (heights (2*n) L.m i) (target (2*n) L i) (y i)

def good {m : ℕ} (y : Fin m → Reply n) := univ.filter fun i ↦ (y i).yes = true

def idx {m : ℕ} (y : Fin m → Reply n) := (good y).orderEmbOfFin rfl

theorem live {m : ℕ} {y : Fin m → Reply n} (j : Fin (good y).card) : (y (idx y j)).yes = true :=
  (mem_filter.mp ((good y).orderEmbOfFin_mem rfl j)).2

variable {y : Fin (N n L.m) → Reply n}

def assemble (ok : Valid D b I L γ c y) : Menu L.G where
  size := (good y).card
  q i := heights (2*n) L.m (idx y i)
  h i := target (2*n) L (idx y i)
  c i := c ⬝ᵥ (y (idx y i)).x
  valid i := ((ok _).1 (live i)).2.2.1 ▸ lattice D _
  distinct := by
    intro i j h
    exact (idx y).injective (unique (congrArg Prod.fst h) (L.e.injective (congrArg Prod.snd h)))

theorem correct (valid : D.Valid) (ok : Valid D b I L γ c y) :
    Correct D b I γ c (assemble ok) (fun i ↦ (y (idx y i)).x) := by
  constructor
  · intro i
    obtain ⟨hx,eq,key,mark⟩ := (ok _).1 (live i)
    exact ⟨hx,eq,key,mark,rfl⟩
  · intro x hx h
    obtain ⟨j,hj,gj⟩ := encode (B := 2*n) L (FlowPrivate.trace D x) (Gain.label γ x)
      (fun i ↦ by simpa using bound valid hx i)
    obtain ⟨yes,best⟩ := (ok j).2 x ⟨hx,h,hj.symm,gj.symm⟩
    have mem : j ∈ good y := mem_filter.mpr ⟨mem_univ _,yes⟩
    obtain ⟨i,rfl⟩ := ((good y).range_orderEmbOfFin rfl).ge mem
    exact ⟨i,hj,gj,best⟩
  · intro i j
    have h := (ok _).1 (live (y := y) i)
    change |heights (2*n) L.m (idx y i) j| ≤ _
    rw [← h.2.2.1]
    exact bound valid h.1 j

end Query
end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # Encoding all answers and compacting the successful ones -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

namespace Query

open Terrain.Sorted.Exc
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {g : ℕ} {n r p : Ω → ℕ}
  {D : ∀ i, Board (Fin (n i)) (r i)} {b : ∀ i, Fin (r i) → ℤ}
  {I : ∀ i, Gain.Box (n i)} {c : ∀ i, Fin (n i) → ℤ}
  {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G}
  {y : ∀ i, Fin (N (n i) (L i).m) → Reply (n i)}

theorem pairCode {j : ∀ i, Fin (N (n i) (L i).m)}
    (size : SP E (fun i ↦ .idx (n i))) (lab : SP E (fun i ↦ (L i).input))
    (i : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .pair (.integerVector (heights (2*n i) (L i).m (j i)))
      (.groupIndex (L i).e (target (2*n i) (L i) (j i)))) := by
  have B := (Run.const E 2).mul size
  have M := orderCode (L := L) lab
  have r := radius B
  have key : SP E (fun i ↦ .groupIndex (L i).e (target (2*n i) (L i) (j i))) := by
    refine (M.unpackVertex ((r.mul r).mul r) i).congr fun i ↦ ?_
    change Value.idx (Graphic.Grid.col (j i)).val =
      Value.idx ((L i).e.symm (target (2*n i) (L i) (j i))).val
    rw [Terrain.Sorted.Exc.target,Equiv.symm_apply_apply]
  exact (heightCode (v := j) B M i).both key

theorem compact (lab : SP E (fun i ↦ (L i).input))
    (cost : SP E (fun i ↦ .integerVector (c i)))
    (replies : SP E (fun i ↦ .vec (N (n i) (L i).m) fun j ↦ (y i j).input))
    (ok : ∀ i, Valid (D i) (b i) (I i) (L i) (γ i) (c i) (y i)) :
    SP E (fun i ↦ (assemble (ok i)).output (L i).e fun j ↦ (y i (idx (y i) j)).x) := by
  have mask : SP E (fun i ↦ .mask (good (y i))) := by
    refine replies.len.mask fun _ l j ↦ ?_
    have flag := ((replies.pull l).get (i := fun i ↦ i.2) j).fst
    exact flag.holds.iff fun i ↦ by simp [good]
  have selected := mask.orderedIndices (r := fun i ↦ (good (y i)).card) fun _ ↦ rfl
  have words : SP E (fun i ↦ .vec (good (y i)).card fun j ↦
      .integerVector (y i (idx (y i) j)).x) := by
    refine selected.len.vec fun _ l j ↦ ?_
    have key := (selected.pull l).get (i := fun i ↦ i.2) j
    exact ((replies.pull l).get (i := fun i ↦ idx (y i.1) i.2) key).snd
  have rows : SP E (fun i ↦ (assemble (ok i)).input (L i).e) := by
    refine selected.len.vec fun _ l j ↦ ?_
    have key := (selected.pull l).get (i := fun i ↦ i.2) j
    have pair := pairCode (L := fun i ↦ L i.1) (j := fun i ↦ idx (y i.1) i.2)
      (cost.len.pull l) (lab.pull l) key
    have word := (words.pull l).get (i := fun i ↦ i.2) j
    have value := (cost.pull l).dot word
    refine (pair.fst.both (pair.snd.both value)).congr fun i ↦ ?_
    simp [assemble,dotProduct]
  exact rows.both words

theorem batch (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ PortChart.boardData (D i)))
    (right : Binary src (fun i ↦ .integerVector (b i)))
    (box : Binary src (fun i ↦ (I i).input))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .labels (L i).e (γ i)))
    (valid : ∀ i, (D i).Valid) (ord : ∀ i, (L i).m ≤ g) :
    ∃ y : ∀ i, Fin (N (n i) (L i).m) → Reply (n i),
      Binary src (fun i ↦ .vec (N (n i) (L i).m) fun j ↦ (y i j).input) ∧
      ∀ i, Valid (D i) (b i) (I i) (L i) (γ i) (c i) (y i) := by
  let m := fun i ↦ N (n i) (L i).m
  have size : Binary src (fun i ↦ .idx (m i)) := by
    refine Binary.map seed (price.pair lab) fun E h ↦ ?_
    exact widthCode ((Run.const E 2).mul h.fst.len) (orderCode (L := L) h.snd)
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start := key.fst.seq (seed.pull Sigma.fst)
  have input := key.fst.seq ((price.pair lab).pull Sigma.fst)
  have pair := Binary.map start (input.pair key.snd) fun E arg ↦
    pairCode (E := E) (n := fun i ↦ n i.1) (p := fun i ↦ p i.1)
      (L := fun i ↦ L i.1) (j := fun i ↦ i.2) arg.fst.fst.len arg.fst.snd arg.snd
  obtain ⟨z,code,ok⟩ := one (g := g) (D := fun i : Steps m ↦ D i.1)
    (b := fun i ↦ b i.1) (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
    (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (q := fun i ↦ heights (2*n i.1) (L i.1).m i.2)
    (a := fun i ↦ target (2*n i.1) (L i.1) i.2)
    start (key.fst.seq (mat.pull Sigma.fst)) (key.fst.seq (right.pull Sigma.fst))
    (key.fst.seq (box.pull Sigma.fst)) input.fst input.snd (key.fst.seq (tags.pull Sigma.fst))
    pair.fst pair.snd (fun i ↦ valid i.1) (fun i ↦ ord i.1)
  exact ⟨fun i j ↦ z ⟨i,j⟩,Binary.tab size code,fun i j ↦ ok ⟨i,j⟩⟩

end Query
end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

/-! # Binary-time extraction of a complete priced table and its physical witnesses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical

open TrimodularIP.Margin

theorem privateTables :
    ∀ {Ω : Type} {src : Ω → Value} {g : ℕ} {n r p : Ω → ℕ}
      {D : ∀ i, Board (Fin (n i)) (r i)} {b : ∀ i, Fin (r i) → ℤ}
      {I : ∀ i, Gain.Box (n i)} {c : ∀ i, Fin (n i) → ℤ}
      {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ PortChart.boardData (D i)) →
      BitData src (fun i ↦ .integerVector (b i)) → BitData src (fun i ↦ (I i).input) →
      BitData src (fun i ↦ .integerVector (c i)) → BitData src (fun i ↦ (L i).input) →
      BitData src (fun i ↦ .labels (L i).e (γ i)) →
      (∀ i, (D i).Valid) → (∀ i, (L i).m ≤ g) →
      ∃ (T : ∀ i, Menu (L i).G) (x : ∀ i, Fin (T i).size → Fin (n i) → ℤ),
        BitData src (fun i ↦ (T i).output (L i).e (x i)) ∧
        ∀ i, Correct (D i) (b i) (I i) (γ i) (c i) (T i) (x i) := by
  intro Ω src g n r p D b I c L γ seed mat rhs box cost lab labels valid ord
  have start := bitData_iff.mp seed
  have price := bitData_iff.mp cost
  have data := bitData_iff.mp lab
  obtain ⟨y,enc,ok⟩ := Query.batch (D := D) (b := b) (I := I) (c := c)
    (L := L) (γ := γ) start (bitData_iff.mp mat) (bitData_iff.mp rhs)
    (bitData_iff.mp box) price data (bitData_iff.mp labels) valid ord
  refine ⟨fun i ↦ Query.assemble (ok i),fun i j ↦ (y i (Query.idx (y i) j)).x,
    bitData_iff.mpr ?_,fun i ↦ Query.correct (valid i) (ok i)⟩
  exact Binary.map start (data.pair (price.pair enc)) fun _ h ↦
    Query.compact h.fst h.snd.fst h.snd.snd ok

end GroupOptimization.DeltaModularIP.Shared.FlowPrivate

end

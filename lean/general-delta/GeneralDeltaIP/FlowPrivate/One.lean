import GeneralDeltaIP.FlowPrivate.Redundant
import GeneralDeltaIP.PortProgram.Results

/-! # A regular pricing query with a prescribed trace and label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


namespace Query

open IP TrimodularIP.Margin Certificates
open private appendCode from GeneralDeltaIP.PortProgram.Results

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
end GroupOptimization.GeneralDeltaIP.FlowPrivate

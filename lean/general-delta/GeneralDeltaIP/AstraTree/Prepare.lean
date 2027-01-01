import GeneralDeltaIP.AstraTree.Window

/-! # Computing a suitable finite instance and its width -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset Paper.S1.Local

variable {I : RawBox} {g W C D k : ℕ} {a : LinearReply I.n} {l u : Vec ℤ I.n}
  {Ω : Type*} {E : Env Ω} {U : Ω → RawBox} {F : ∀ i, Range (U i)}


theorem prepareFinite {x y : ∀ i, Vec ℤ (U i).n} {W : Ω → ℕ}
    (arg : Act E (fun i ↦ (U i).input)) (d : Act E (fun i ↦ .idx (W i)))
    (ll : ∀ i, (U i).lower = fun j ↦ some (x i j))
    (uu : ∀ i, (U i).upper = fun j ↦ some (y i j))
    (width : ∀ i, W i = univ.sup fun j ↦ (y i j-x i j).toNat) :
    Computes E fun i ↦ Prepared (U i) (W i) := by
  have b : Act E (fun i ↦ (LinearReply.infeasible (n := (U i).n)).encode) :=
    mapAct arg.fst arg fun V _ ↦ (Run.const V 0).both (Run.no V)
  have produce (f : ∀ i, Vec (Option ℤ) (U i).n) (z : ∀ i, Vec ℤ (U i).n)
      (a : Act E (fun i ↦ .ends (f i))) (e : ∀ i, f i = fun j ↦ some (z i j)) :
      Act E (fun i ↦ .integerVector (z i)) := by
    refine mapAct arg.fst a fun _ h ↦ h.len.vector fun _ s j ↦ ?_
    exact ((h.pull s).get (i := fun i ↦ i.2) j).snd.congr fun i ↦ by rw [e]; rfl
  have a := arg.snd.snd.snd.snd
  refine ⟨_,d.pair (b.pair ((produce _ _ a.fst ll).pair (produce _ _ a.snd.fst uu))),
    fun i ↦ ⟨_,_,_,rfl,?_⟩⟩
  rw [width]
  exact finite_ok (ll i) (uu i)

theorem prepareInfinite {C : Ω → ℕ}
    (arg : Act E (fun i ↦ (U i).input)) (d : Act E (fun i ↦ .idx (C i)))
    (hg : 1 ≤ g) (m : ∀ i, (U i).L.m ≤ g) (b : ∀ i, (U i).CircuitBound (C i)) :
    Computes E fun i ↦ Prepared (U i) (2*((U i).n+g)*C i) := by
  obtain ⟨_,z,h⟩ := RawBox.clipAct (U := U) arg d hg m b
  choose a l u eq ok using h
  have w : Act E (fun i ↦ .pair (a i).encode
      (.pair (.integerVector (l i)) (.integerVector (u i)))) := actCongr z eq
  have width : Act E (fun i ↦ .idx (2*((U i).n+g)*C i)) := by
    refine mapAct arg.fst (d.pair w.snd.fst) fun V h ↦ ?_
    exact ((Run.const V 2).mul (h.snd.len.add (Run.const V g))).mul h.fst
  have limits : Act E (fun i ↦ .pair (.integerVector (lo (U i) (l i)))
      (.integerVector (hi (U i) (u i)))) := by
    refine mapAct arg.fst (arg.snd.snd.snd.snd.pair w.snd) fun V h ↦ Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
    · refine h.snd.fst.len.vector fun _ s j ↦ ?_
      have x := (h.fst.fst.pull s).get (i := fun i ↦ i.2) j
      have y := (h.snd.fst.pull s).entry j
      exact (x.fst.holds.iteQ (y.maxQ x.snd) y).congr fun i ↦ by
        cases he : (U i.1).lower i.2 <;> simp [lo,he]
    refine h.snd.snd.len.vector fun _ s j ↦ ?_
    have x := (h.fst.snd.fst.pull s).get (i := fun i ↦ i.2) j
    have y := (h.snd.snd.pull s).entry j
    exact (x.fst.holds.iteQ (y.minQ x.snd) y).congr fun i ↦ by
      cases he : (U i.1).upper i.2 <;> simp [hi,he]
  exact ⟨_,width.pair (w.fst.pair limits),fun i ↦ ⟨_,_,_,rfl,infinite_ok (ok i)⟩⟩

def Range.needs : Range I → Prop
  | .finite .. => False
  | .infinite .. => True

def Range.index : Range I → ℕ
  | .finite l u _ _ => univ.sup fun j ↦ (u j-l j).toNat
  | .infinite c _ _ => c

theorem prepare (arg : Act E (fun i ↦ (U i).input))
    (d : Act E (fun i ↦ (F i).data)) (hg : 1 ≤ g) (m : ∀ i, (U i).L.m ≤ g) :
    Computes E fun i ↦ Prepared (U i) ((F i).width g) := by
  apply branchAct (C := fun i ↦ (F i).needs)
  · have r : Act E (fun i ↦ .pair (.bit (decide (F i).needs)) (.idx (F i).index)) := by
      exact actCongr d fun i ↦ by
        cases e : F i with
        | finite l u r s =>
          rw [decide_eq_false (show ¬(Range.finite l u r s : Range (U i)).needs from id)]
          rfl
        | infinite c p h =>
          rw [decide_eq_true (show (Range.infinite c p h : Range (U i)).needs from trivial)]
          rfl
    exact r.fst
  · let B := {i // (F i).needs}
    have split (i : B) : ∃ c, (F i.val).data = .pair (.bit true) (.idx c) ∧
        (U i.val).CircuitBound c ∧ (F i.val).width g = 2*((U i.val).n+g)*c := by
      have a := i.2
      cases e : F i.val with
      | finite _ _ _ _ => simp [e,Range.needs] at a
      | infinite c _ h => exact ⟨_,rfl,h,rfl⟩
    choose c hc b eq using split
    have y := prepareInfinite (U := fun i : B ↦ U i.val) (actOn arg _)
      (actCongr (actOn d _) hc).snd hg (fun i ↦ m i.val) b
    obtain ⟨z,r,t⟩ := y
    exact ⟨z,r,fun i ↦ by dsimp only; rw [eq i]; exact t i⟩
  let B := {i // ¬(F i).needs}
  have split (i : B) : ∃ l u : Vec ℤ (U i.val).n, (F i.val).data = .pair (.bit false) (.idx ((F i.val).width g)) ∧
      (U i.val).lower = (fun j ↦ some (l j)) ∧ (U i.val).upper = (fun j ↦ some (u j)) ∧
      (F i.val).width g = univ.sup fun j ↦ (u j-l j).toNat := by
    have a := i.2
    cases e : F i.val with
    | finite l u r s => exact ⟨l,u,rfl,r,s,rfl⟩
    | infinite _ _ _ => simp [e,Range.needs] at a
  choose l u hl a b eq using split
  exact prepareFinite (U := fun i : B ↦ U i.val) (actOn arg _)
    (actCongr (actOn d _) hl).snd a b eq

end GroupOptimization.GeneralDeltaIP.Astra.Shore

import GeneralDeltaIP.Paper3.WallProgramIndex
import GeneralDeltaIP.Paper3.WallProgram

/-! # Exact acceptance on original physical labels -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

open Saturation Cap

variable {G : Host} {k : ℕ}

def Node.level (u : Node G k) (L : Submodule ℚ (Fin G.N → ℚ)) :=
  cost (copies L u.f) u.space

def reply (u : Node G k) (L : Submodule ℚ (Fin G.N → ℚ)) (out : Value) :=
  ∃ (ok : Bool) (y : Value), out = .pair (.bit ok) y ∧
    (ok = true → solved G L y (Set.range u.f)) ∧ (u.level L ≤ k+2 → ok = true)

namespace Route
variable {u : Node G 0} (R : Route u)

def allLabels := u.f ∘ R.label

theorem orient (s : Subdivision.Steps R.M.d → Bool) :
    copies (RationalWall.signed R.M.d s) R.order =
      (Cap.rowSpace (incidence R.tail R.head)).map (RationalWall.turn (s ∘ R.order)) := by
  have eq : Cap.rowSpace (incidence R.tail R.head) = Subdivision.tension ℚ R.tail R.head :=
    gradients _ _ _
  rw [eq]
  let inc := R.M.nodes
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,rfl⟩
    let z := Function.extend inc p 0
    have val (v) : z (R.M.nodes v) = p v := R.M.vertices.extend_apply p 0 v
    refine ⟨_,⟨z,rfl⟩,?_⟩
    funext j
    simp [Subdivision.diff,RationalWall.turn,tail,head,val]
  rintro ⟨_,⟨p,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨p ∘ R.M.nodes,rfl⟩,rfl⟩,rfl⟩

theorem match_sign (L : Submodule ℚ (Fin G.N → ℚ)) (s : Fin R.l → Bool) :
    copies L R.allLabels = (Cap.rowSpace (incidence R.tail R.head)).map (RationalWall.turn s) ↔
    copies (copies L u.f) R.M.steps = RationalWall.signed R.M.d (s ∘ R.order.symm) := by
  have e : (s ∘ R.order.symm) ∘ R.order = s := by ext; simp
  have h := R.orient (s ∘ R.order.symm)
  rw [e] at h
  rw [← h,← show copies (copies (copies L u.f) R.M.steps) R.order = copies L R.allLabels by
    rw [copies_comp,copies_comp]; rfl]
  constructor
  · intro eq
    simpa only [copies_leftInverse _ R.order.apply_symm_apply] using
      congrArg (fun U ↦ copies U R.order.symm) eq
  intro eq
  rw [eq]

def start := G.a ∘ R.allLabels
def stop := G.b ∘ R.allLabels

def adjustSign (s : Fin R.l → Bool) (j : Fin R.l) :=
  if R.start j = R.tail j then s j else !(s j)

theorem twice (s : Fin R.l → Bool) : R.adjustSign (R.adjustSign s) = s := by
  funext j
  unfold adjustSign
  split <;> simp

theorem switch (s : Fin R.l → Bool) :
    (Cap.rowSpace (incidence R.start R.stop)).map (RationalWall.turn s) =
    (Cap.rowSpace (incidence R.tail R.head)).map (RationalWall.turn (R.adjustSign s)) := by
  have eq (p : Fin G.v → ℚ) :
      RationalWall.turn s (Subdivision.diff ℚ R.start R.stop p) =
      RationalWall.turn (R.adjustSign s) (Subdivision.diff ℚ R.tail R.head p) := by
    funext j
    have jn : (R.start j = R.tail j ∧ R.stop j = R.head j) ∨
        (R.start j = R.head j ∧ R.stop j = R.tail j) := R.M.reads (R.order j)
    change (if s j then -(p (R.stop j) - p (R.start j)) else p (R.stop j) - p (R.start j)) =
      (if R.adjustSign s j then -(p (R.head j) - p (R.tail j)) else p (R.head j) - p (R.tail j))
    rcases jn with ⟨a,b⟩|⟨a,b⟩
    · simp [adjustSign,a,b]
    by_cases z : R.head j = R.tail j
    · simp [adjustSign,a,b,z]
    cases h : s j <;> simp [adjustSign,a,b,z,h]
  have rewrite (a b : Fin R.l → Fin G.v) :
      Cap.rowSpace (incidence a b) = Subdivision.tension ℚ a b := gradients _ _ _
  rw [rewrite,rewrite]
  ext x
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨_,⟨p,rfl⟩,(eq p).symm⟩
  rintro ⟨_,⟨p,rfl⟩,rfl⟩
  exact ⟨_,⟨p,rfl⟩,eq p⟩

theorem presented (L : Submodule ℚ (Fin G.N → ℚ)) (s : Fin R.l → Bool)
    (good : copies L R.allLabels =
      (Cap.rowSpace (incidence R.start R.stop)).map (RationalWall.turn s)) :
    solved G L (.pair (directed R.allLabels R.start R.stop) (.vec R.l fun j ↦ .bit (s j)))
      (Set.range u.f) := by
  let M : Mapping G.a G.b (Set.range u.f) (lo G.t) (hi G.t) :=
    ⟨R.M.d,R.M.nodes,u.f ∘ R.M.steps,R.M.vertices,u.inj.comp R.M.edges,
      fun j ↦ ⟨_,rfl⟩,R.M.reads⟩
  refine ⟨M,R.l,R.order,s,rfl,?_,R.adjustSign s ∘ R.order.symm,?_⟩
  · have eq : Cap.rowSpace (incidence R.start R.stop) = Subdivision.tension ℚ R.start R.stop :=
      gradients _ _ _
    rw [eq] at good
    exact good
  rw [R.switch] at good
  exact (copies_comp L u.f R.M.steps).symm.trans ((R.match_sign L _).mp good)

theorem some_sign (L : Submodule ℚ (Fin G.N → ℚ)) (bound : u.level L ≤ 0+2) :
    ∃ s, copies L R.allLabels = (Cap.rowSpace (incidence R.start R.stop)).map (RationalWall.turn s) := by
  have low := rho_pos (copies L u.f)
  have near := Binary.distance_le_codimSum (modTwo (copies L u.f)) u.space
  unfold Node.level cost at bound
  have eq := (Binary.distance_eq_zero_iff (modTwo (copies L u.f)) u.space).mp (by omega)
  obtain ⟨s,hs⟩ := finish (by omega) eq R.M
  refine ⟨R.adjustSign (s ∘ R.order),?_⟩
  rw [R.switch,R.twice,R.match_sign]
  rw [show (s ∘ R.order) ∘ R.order.symm = s from by ext; simp]
  exact hs

end Route

theorem leaf {Ω : Type} {E : Env Ω} {G : Ω → Host} {u : ∀ i, Node (G i) 0}
    {r : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (G i).N) ℤ}
    {R : ∀ i, Route (u i)} (U : SP E fun i ↦ (u i).data)
    (A : SP E fun i ↦ .integerMatrix (H i)) (D : SP E fun i ↦ (R i).data) :
    ∃ out, SP E out ∧ ∀ i, reply (u i) (Cap.rowSpace (H i)) (out i) := by
  have f := compose (a := fun i ↦ (u i).f) (f := fun i ↦ (R i).label) U.snd.fst D
  have x := compose (a := fun i ↦ (G i).a) (f := fun i ↦ (R i).allLabels) U.fst.snd.fst f
  have y := compose (a := fun i ↦ (G i).b) (f := fun i ↦ (R i).allLabels) U.fst.snd.snd f
  have inc := incidenceCode (a := fun i ↦ (R i).start) (b := fun i ↦ (R i).stop)
    U.fst.fst.fst x y
  obtain ⟨out,o,h⟩ := compute (H := fun i ↦ (H i).submatrix id (R i).allLabels)
    f.len inc (A.pickColumns f)
  choose ok s eq correct good using h
  have code := o.congr eq
  refine ⟨_,code.fst.both ((f.both (x.both y)).both code.snd),fun i ↦ ⟨ok i,_,rfl,?_,?_⟩⟩
  · intro yes
    exact (R i).presented _ _ ((Replication.span_read (K := ℚ) _ _).symm.trans (good i yes))
  intro bound
  apply (correct i).mpr
  obtain ⟨b,hb⟩ := (R i).some_sign _ bound
  exact ⟨b,(Replication.span_read (K := ℚ) _ _).trans hb⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Support

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open LP
variable {s : LPSolver} {v : Fractions p} {w : Fractions n}

def FaceRows (A : Mat ℤ p n) (v : Vec ℚ p) (w : Vec ℚ n) (E : Finset (Fin p)) :=
  LinearIndepOn ℚ (overQ A).row E ∧ w ∈ Submodule.span ℚ ((overQ A).row '' E) ∧
    ∀ z, overQ A *ᵥ z ≤ v → ((∀ y, overQ A *ᵥ y ≤ v → w ⬝ᵥ y ≤ w ⬝ᵥ z) ↔
      ∀ i ∈ E, (overQ A *ᵥ z) i = v i)

theorem values {u v : Fractions n} (e : Value.fractions u = .fractions v) : u.val = v.val := by
  have aux {x y : Vec ℚ n} (e : Value.rats x = .rats y) : x = y := by
    unfold Value.rats at e
    injection e with _ h
    exact funext fun i ↦ Value.rat.inj (congrFun h i)
  obtain ⟨h,g⟩ := Value.pair.inj e
  ext i
  exact congrArg₂ (· / ·) (congrFun (aux h) i) (congrFun (aux g) i)

theorem independentReply (ok : LPCorrect s) {X : Fractions n} {Y : Fractions p}
    (e : result s A v w = package true true (.pair (.fractions X) (.fractions Y))) :
    LinearIndepOn ℚ (overQ A).row (supp Y.val) := by
  have h := call_valid ok (overQ A) (intVec ℚ (clearVec v)) (intVec ℚ (clearVec w))
  unfold result at e
  dsimp only at e
  rcases h with ⟨tag,_⟩|⟨tag,hx,hy,he,hv,hb⟩|⟨tag,_⟩
  · simp [tag,package] at e
  · rw [ite_eq_right (by omega),ite_eq_left tag] at e
    have od := (optima hx ((dualQ _).mpr ⟨hy,he⟩) (hv.trans hb.symm)).2
    obtain ⟨Z,ez,_,_,vert⟩ := repair_ok ok od (positive w)
    have f := values (ez.symm.trans (Value.pair.inj (Value.pair.inj e).2).2)
    have ind := independent (vert (dual_rank _))
    have hs : supp ((factor w : ℚ) • Z.val) = supp Y.val := by
      ext i
      simp [f,(posQ w).ne']
    rwa [hs] at ind
  simp [tag,package] at e

theorem face (ok : LPCorrect s)
    (ha : {z | overQ A *ᵥ z ≤ v.val}.Nonempty)
    (hb : Bornology.IsBounded {z | overQ A *ᵥ z ≤ v.val}) :
    ∃ (X : Fractions n) (Y : Fractions p),
      result s A v w = package true true (.pair (.fractions X) (.fractions Y)) ∧
      FaceRows A v.val w.val (supp Y.val) := by
  rcases correct ok A v w with ⟨y,_,hy⟩|⟨x,d,_,hx,hd,lt⟩|⟨x,y,e,hx,hy,he,eq,_⟩
  · exact (noPoint hy ha).elim
  · rw [bounded hb hx hd,dotProduct_zero] at lt
    exact (lt_irrefl _ lt).elim
  exact ⟨x,y,e,independentReply ok e,he ▸ spans,tight hx hy he eq⟩

namespace Input

def valid (I : Input) := {z | overQ I.A *ᵥ z ≤ I.b.val}.Nonempty ∧
  Bornology.IsBounded {z | overQ I.A *ᵥ z ≤ I.b.val}

abbrev domain := {I : Input // I.valid}

theorem faces :
    ∃ (q : ICode) (d e : ℕ), ∀ I : domain,
      Runs q d e I.val.size I.val.src (fun out ↦ ∃ E,
        out = .mask E ∧ FaceRows I.val.A I.val.b.val I.val.c.val E) := by
  obtain ⟨s,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  choose X Y eq hy using fun I : domain ↦ face (w := I.val.c) ok I.property.1 I.property.2
  let E := env.on valid
  have hr : SP E (fun I ↦ package true true (.pair (.fractions (X I)) (.fractions (Y I)))) :=
    ((program prog).pull (env.on_lift valid)).congr eq
  have hY : SP E (fun I ↦ .fractions (Y I)) := hr.snd.snd
  have mask : SP E (fun I ↦ .mask (supp (Y I).val)) := by
    have f := hY.fractionValues
    refine f.len.mask fun D l hi ↦ ?_
    exact (((f.pull l).entry hi).eqQ (Run.zeroQ D)).not.congr fun i ↦ by simp
  have arg : Act E (fun I ↦ I.val.src) := Act.arg E rfl
  have run : Act E (fun I ↦ .mask (supp (Y I).val)) := by
    apply arg.snd.snd.fst.fst.len.byZero
    · let F := E.on fun I ↦ I.val.p = 0
      have h : Act F (fun I ↦ I.val.val.src) := Act.arg F rfl
      have z (I : {I : domain // I.val.p = 0}) :
          Value.mask (supp (Y I.val).val) = .integerMatrix I.val.val.A := by
        apply Value.vec_eq rfl
        intro i; have := i.isLt;have := I.property;omega
      simp only [z]
      exact h.snd.fst
    let F := E.on fun I ↦ ¬I.val.p = 0
    have h : Act F (fun I ↦ I.val.val.src) := Act.arg F rfl
    exact Act.begin (E := F) (fun _ ↦ rfl) h h.snd.snd.fst (fun I ↦ Nat.pos_of_ne_zero I.property)
      (mask.pull (E.on_lift _))
  exact Act.finish (N := fun I : domain ↦ I.val.size) (src := fun I ↦ I.val.src)
    (h := words.pull (fun I : domain ↦ I.val)) run fun I ↦ ⟨_,rfl,hy I⟩
end Input

end GroupOptimization.GroupConstrainedIP.Certificates

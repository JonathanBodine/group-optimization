import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Startup

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP
open scoped Classical

universe v
variable {Ω : Type v} {E : Env Ω} {p n m k : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {b : ∀ u, Vec ℤ (p u)} {c : ∀ u, Vec ℤ (n u)}
  {x : ∀ u, Vec ℚ (n u)} {solve : LPSolver}

variable {a b' y : Ω → Value} {w : ∀ u, Fractions (p u)}

def Act (E : Env Ω) (y : Ω → Value) := ∃ q, Seed.Integral.Runs E.N E.pre E.src q y

theorem Act.pair (h : Act E a) (k : Act E b') : Act E (fun u ↦ .pair (a u) (b' u)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.pair k⟩

theorem Act.fst (h : Act E (fun u ↦ .pair (a u) (b' u))) : Act E a := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.comp h.out.first⟩

theorem Act.snd (h : Act E (fun u ↦ .pair (a u) (b' u))) : Act E b' := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.comp h.out.second⟩

theorem Act.arg (E : Env Ω) (h : E.src = fun u ↦ .pair (a u) (b' u)) :
    Act E (fun u ↦ .pair (a u) (b' u)) := by
  have fit : Seed.Integral.Fits E.N E.pre E.src := ⟨E.words,E.width⟩
  rw [h] at fit
  unfold Act
  rw [h]
  exact ⟨_,fit.first.pair fit.second⟩

theorem Act.reg (h : Act E a) (op : Prim) (aux : WithLiterals.Prim)
    (e : ∀ u, aux.eval (a u) = some (b' u))
    (he : ∀ u, op.eval (a u) = some (b' u)) : Act E b' := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.comp (h.out.prim op aux e he)⟩

theorem Act.len {f : ∀ u, Fin (n u) → Value} (h : Act E (fun u ↦ .vec (n u) (f u))) :
    Act E (fun u ↦ .idx (n u)) := h.reg .len .len (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem Act.bool (h : Act E (fun u ↦ .idx (n u))) (v : Bool) : Act E (fun _ ↦ .bit v) := by
  have yes : Act E (fun _ ↦ .bit true) :=
    (h.pair h).reg .eq .eq (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval])
  cases v
  · exact yes.reg .not .not (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact yes

theorem Act.empty (h : Act E (fun u ↦ .idx (n u))) :
    Act E (fun u ↦ .bit (decide (n u = 0))) := by
  have zero : Act E (fun _ ↦ .idx 0) :=
    (h.pair h).reg .sub .sub (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval])
  exact (h.pair zero).reg .eq .eq (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem Act.byZero (h : Act E (fun u ↦ .idx (n u)))
    (yes : Act (E.on fun u ↦ n u = 0) (fun u ↦ y u.val))
    (no : Act (E.on fun u ↦ ¬n u = 0) (fun u ↦ y u.val)) :
    Act E y := by
  obtain ⟨_,test⟩ := h.empty
  exact Seed.Integral.split (E := E) (a := y) (C := fun u ↦ n u = 0) test yes no

theorem Act.beginInteger (h : Act E E.src)
    (hw : Act E (fun u ↦ .fractions (w u))) (hp : ∀ u, 0 < p u) (hy : ISP E y) :
    Act E y := by
  obtain ⟨_,same⟩ := h
  obtain ⟨_,den⟩ := hw.snd
  have pad := same.pair (den.pair same)
  have first := pad.comp (Seed.Integral.start hp pad.out)
  have dk := first.comp first.out.first
  have unit := dk.comp dk.out.first
  let i := fun u ↦ (⟨0,hp u⟩ : Fin (p u))
  have z : Act E (fun _ ↦ .idx 0) :=
    ⟨_,(unit.pair unit).comp ((unit.pair unit).out.prim .sub .sub (fun _ ↦ rfl) (fun _ ↦ rfl))⟩
  have t : Act E (fun u ↦ .rat ((w u).den (i u))) :=
    (hw.snd.pair z).reg .get .get (fun u ↦ by simp [WithLiterals.Prim.eval,Value.rats,hp u,i])
      (fun u ↦ by simp [Prim.eval,Value.rats,hp u,i])
  have nz (u) : ((w u).den (i u) : ℚ) ≠ 0 := by exact_mod_cast ((w u).pos _).ne'
  have q : Act E (fun _ ↦ .rat 1) :=
    (t.pair t).reg .divQ .divQ (fun u ↦ by simp [WithLiterals.Prim.eval,nz u])
      (fun u ↦ by simp [Prim.eval,nz u])
  obtain ⟨_,one⟩ := q
  obtain ⟨_,run⟩ := Seed.Integral.simulated hy
  exact ⟨_,((unit.pair one).pair same).comp run⟩


theorem Act.begin (hs : ∀ u, E.oracle u = silent) (h : Act E E.src)
    (hw : Act E (fun u ↦ .fractions (w u))) (hp : ∀ u, 0 < p u) (hy : SP E y) :
    Act E y :=
  Act.beginInteger h hw hp (hy.integer hs)

def make (N : Ω → ℕ) (src : Ω → Value) (h : Time N fun u ↦ (src u).words) : Env Ω :=
  ⟨fun _ ↦ silent,N,src,fun u B ↦ (src u).width ≤ B,h,Small.budget fun _ _ ht ↦ ht⟩

theorem Act.finish {N : Ω → ℕ} {src : Ω → Value} {h : Time N fun u ↦ (src u).words}
    {accept : Ω → Value → Prop} (a : Act (make N src h) y) (ok : ∀ u, accept u (y u)) :
    ∃ (q : ICode) (d e : ℕ), ∀ u, Runs q d e (N u) (src u) (accept u) := by
  obtain ⟨q,t,he,ht,e,hb⟩ := a
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,fun u ↦ ⟨t u,y u,he u,(Seed.Integral.noCalls (he u)).1,?_,?_,ok u⟩⟩
  · rw [one_mul]; exact hd u
  rw [one_mul]; exact hb u (src u).width le_rfl

end GroupOptimization.GroupConstrainedIP.Certificates

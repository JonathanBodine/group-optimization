import GeneralDeltaChallenges.AstraStable
import GeneralDeltaIP.Paper6.PackingSolve

/-! # Pairing a maximum stable set with a certificate for the same weights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable Paper.S6 Paper.S6.OddPacking
open GroupConstrainedIP.Certificates TrimodularIP.Program

theorem weighted : Weighted := by
  refine ⟨strongStable,fun k ↦ ?_⟩
  let src := fun i : Job k ↦ Stable.input i.G univ i.w
  have words : Time (@Job.n k) (fun i ↦ (src i).words) :=
    Shelf.Job.words.pull (fun i : Job k ↦ ⟨i.n,i.G,univ,i.w,i.pack⟩)
  let E := make Job.n src words
  have a : Act E src := Act.arg _ rfl
  obtain ⟨q,u,e,r⟩ := strongStable k
  obtain ⟨v,b,h⟩ := subroutine a (s := Job.n) (P := fun i z ↦
      ∃ Y, z = (Numbering.fin i.n).bits Y ∧ Optimum i.G univ i.w Y)
    Small.base (fun i ↦ r i.G univ i.w i.pack)
  obtain ⟨out,c,t⟩ := solveMenu (n := Job.n) (G := Job.G) (w := Job.w)
    Job.simple Job.pack Job.sat a
  obtain ⟨p,d,f,run⟩ := Act.finish (N := Job.n) (src := src) (h := words)
    (accept := fun i y ↦ ∃ (S : Finset (Fin i.n)) (m : ℕ) (T : Fin m → Item (Fin i.n))
      (x : IP.Fractions m), y = .pair ((Numbering.fin i.n).bits S) (output T x) ∧
      Optimum i.G univ i.w S ∧ Certificate i.G i.w k T x.val)
    (b.pair c) (fun i ↦ by
      obtain ⟨S,eq,ok⟩ := h i
      obtain ⟨m,T,x,e,hx⟩ := t i
      exact ⟨S,m,T,x,by rw [eq,e],ok,hx⟩)
  exact ⟨p,d,f,fun {n} G w simple pack sat ↦ run ⟨n,G,w,simple,pack,sat⟩⟩

theorem carving : Carving := by
  intro k n G w simple pack sat θ bound
  obtain ⟨q,d,e,r⟩ := weighted.2 k
  obtain ⟨_,_,_,_,_,_,S,m,T,x,_,opt,cert⟩ := r G w simple pack sat
  have sum_cast (f : Fin m → ℚ) : ((∑ i, f i : ℚ):ℝ) = ∑ i, (f i : ℝ) :=
    map_sum (Rat.castHom ℝ) _ _
  have ite_cast (p : Prop) [Decidable p] (v : ℚ) :
      ((if p then v else 0 : ℚ) : ℝ) = if p then (v:ℝ) else 0 := by split <;> simp
  have h := bound _ T (fun i ↦ (x.val i:ℝ)) (fun i ↦ Rat.cast_nonneg.mpr (cert.nonneg i))
    (fun i hi ↦ cert.valid i (by simpa using hi)) (fun i ↦ by
      simpa only [sum_cast,ite_cast,Rat.cast_intCast] using
        congrArg (fun z : ℚ ↦ (z:ℝ)) (cert.saturation i))
  have g := (Rat.cast_le (K := ℝ)).mpr (cert.loss S opt)
  simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat,
    sum_cast,ite_cast,opt.2.2] at g
  exact g.trans (mul_le_mul_of_nonneg_left h (by positivity))

end GroupOptimization.GeneralDeltaIP.Astra.StableSets

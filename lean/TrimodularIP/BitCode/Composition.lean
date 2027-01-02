import TrimodularIP.BitCode.Blocks
import TrimodularIP.Adaptive.TokenCode
import TrimodularIP.SupportCode.Rows

/-!
# Lemma 3.3. From a representative to a feasible point or a cut
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



/-- Compute the row mask from the representative and apply the timed
enumeration. The witness to the modular dependence is discarded. -/
theorem timedDynamic : DynamicRepresentative := by
  intro Ω K m n X v u B D p t w z H r s x hf hm h ht hu hs hx ha hb
  let payload := fun i ↦ queryInput (X i) (w i) (t i) (s i) (Positive.Pad.matrix (D i))
    (r i) (x i) (p i)
  let src := fun i ↦ Value.pair (payload i) (budget (m i) (K i))
  let E := binaryEnv src
  have raw : SP E src := Run.arg _
  have hsrc := raw.fst
  have dd := hsrc.snd.snd.snd.snd
  obtain ⟨J,hJ,c⟩ := closeRowsCode (K := K) (r := r) (x := x)
    h ht hu hx ha hb dd.fst dd.snd.fst dd.snd.snd.fst
  let I := fun i ↦ (⟨K i,m i,n i,X i,w i,t i,u i,s i,J i,p i,hf i,hm i,hs i,c i⟩ : Job)
  have hrows : SP E (fun i ↦ (I i).src) :=
    hsrc.fst.both ((hsrc.snd.fst.both (hsrc.snd.snd.fst.both hsrc.snd.snd.snd.fst)).both
      (hJ.both dd.snd.snd.snd))
  have a : Binary src src := Certificates.Act.arg _ rfl
  obtain ⟨_,q⟩ := a.fst.fst.pair a
  obtain ⟨_,prog⟩ := Seed.Integral.simulated ((hrows.both raw.snd).integer (fun _ ↦ rfl))
  have pre : Binary src (fun i ↦ (I i).packed) := ⟨_,q.comp prog⟩
  exact (Job.dynamic.pull I).pre pre

/-- At a fixed budget the padded length is polynomial in the box size. -/
theorem timedNearby : FromRepresentative := by
  intro K Ω m n X v u B D p t w z H r s x hf hm h ht hu hs hx ha hb
  let src := fun i ↦ queryInput (X i) (w i) (t i) (s i) (Positive.Pad.matrix (D i))
    (r i) (x i) (p i)
  have a : Binary src src := Certificates.Act.arg _ rfl
  have b : Binary src (fun i ↦ budget (m i) K) :=
    Binary.map a.fst a fun _ v ↦ budgetFixed K v.snd.fst.fst.len
  exact (timedDynamic (fun _ ↦ K) (w := w) (t := t) (r := r) (x := x)
    hf hm h ht hu hs hx ha hb).pre (a.pair b)

end GroupOptimization.TrimodularIP.Nearby

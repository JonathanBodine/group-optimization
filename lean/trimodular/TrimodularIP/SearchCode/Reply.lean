import TrimodularIP.SearchCode.BoxIntegral
import TrimodularIP.SearchCode.Probe
import TrimodularIP.FallbackCode.Interface

/-! # Reading a representative reply and a failed price search -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.OuterJob

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

variable {I : OuterJob} {s : Fractions I.m} {u : Point I.n} {out : Value}

/-- A success without an integer witness must still have the trial-dependent guarantee. -/
def Tagged (I : OuterJob) (u : Point I.n) (out : Value) :=
  (∃ v, out = .pair (.bit true) v ∧ I.X.TrialAnswer I.w I.t I.T true) ∨
  (∃ a : Vec ℤ I.m, out = .pair (.bit false) (.integerVector a) ∧ I.X.MarginOne u I.w I.t a)

def yes := Value.pair (.bit true) (.bit true)

def fixTag : Value → Value
  | .pair (.bit true) _ => yes
  | v => v

def unbox : Value → Value
  | .pair (.bit true) v => v
  | _ => yes

theorem tagged (h : Nearby.answer I.X I.w I.t u out) : I.Tagged u out := by
  rcases h with ⟨z,rfl,hz⟩|h
  · exact .inl ⟨_,rfl,trial_yes ⟨z,hz⟩⟩
  exact .inr h

theorem correct (hs : liftQ s.val = I.X.slack u) (h : I.Tagged u out) :
    I.answer s.val (fixTag out) := by
  rcases h with ⟨v,rfl,h⟩|⟨a,rfl,h⟩
  · exact ⟨.inl true,rfl,h⟩
  refine ⟨.inr (fun i ↦ (a i : ℚ)),rfl,?_,?_⟩
  · intro i
    rcases h.1 i with e | e | e <;> norm_num [e]
  rintro _ ⟨y,hy,rfl⟩
  have he : toReal (fun i ↦ (a i : ℚ)) = realVec a := funext fun _ ↦ Rat.cast_intCast _
  change toReal s.val = I.X.slack u at hs
  rw [he,hs]
  exact le_trans (by norm_num) (h.2 y hy)

section
variable {Ω : Type} {G : Ω → OuterJob} {src v : Ω → Value}
    {x : ∀ i, Point (G i).n} {a : ∀ i, Fractions (G i).m}

theorem finishTagged (seed : Binary src (fun _ ↦ Seed.seed true))
    (h : Procedure src (fun i ↦ (G i).Tagged (x i)))
    (hs : ∀ i, liftQ (a i).val = (G i).X.slack (x i)) :
    Procedure src (fun i ↦ (G i).answer (a i).val) := by
  obtain ⟨out,ho,ok⟩ := Procedure.iff_binary.mp h
  have shape (i) : ∃ (b : Bool) (v : Value), out i = .pair (.bit b) v := by
    rcases ok i with ⟨_,e,_⟩|⟨_,e,_⟩
    · exact ⟨_,_,e⟩
    exact ⟨_,_,e⟩
  choose b z e using shape
  have r : Binary src (fun i ↦ fixTag (out i)) := by
    refine Binary.map seed (ho.congr e) fun D g ↦ ?_
    refine (g.fst.holds.ite ((Run.yes D).both (.yes D)) g).congr fun i ↦ ?_
    rw [e]
    cases b i <;> rfl
  exact r.result fun i ↦ correct (hs i) (ok i)

theorem unboxCode {J : Ω → PriceJob} (seed : Binary src (fun _ ↦ Seed.seed true))
    (h : Binary src v) (ok : ∀ i, (J i).problem.result (v i)) :
    Binary src (fun i ↦ unbox (v i)) := by
  have shape (i) : ∃ (b : Bool) (a : Value), v i = .pair (.bit b) a := by
    rcases ok i with ⟨a,e,_⟩ | ⟨e,_⟩
    · exact ⟨true,a,e⟩
    exact ⟨false,.bit false,e⟩
  choose b a e using shape
  refine Binary.map seed (h.congr e) fun D g ↦ ?_
  refine (g.fst.holds.ite g.snd ((Run.yes D).both (.yes D))).congr fun i ↦ ?_
  rw [e]
  cases b i <;> rfl

end
end GroupOptimization.TrimodularIP.UnitBox.OuterJob

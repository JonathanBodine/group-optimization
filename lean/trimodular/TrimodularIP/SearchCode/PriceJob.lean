import TrimodularIP.Adaptive.Token
import TrimodularIP.SearchCode.Price
import TrimodularIP.Algorithm.Inner

/-!
# The input and output contracts of the nested price search

The row positions are numbered explicitly. Only D, γ, x′, T and the
outer data used by the representative procedure enter the program.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP IP Polyhedra Margin
open scoped Classical

structure PriceJob where
  m : ℕ
  n : ℕ
  D : Mat ℤ m n
  γ : Vec ℤ n
  x : Fractions m
  T : ℕ
  aux : Value
  z : Point n
  accept : Value → Prop
  pos : 0 < m
  position : toReal x.val = realMat D *ᵥ z

namespace PriceJob
variable (J : PriceJob)

def data : Value := .pair (.integerMatrix J.D)
  (.pair (.integerVector J.γ) (.pair (.fractions J.x) (.pair (UnitBox.token J.m J.T) J.aux)))

def src : Value := .pair (Seed.seed true) J.data

def problem : Problem where
  k := J.m
  P := priceLP J.x J.T
  data := J.data
  S := {c | Prices J.D J.γ J.z J.T c}
  accept := J.accept
  box := by
    rw [priceLP_points]
    intro c hc i
    obtain ⟨a,b,_⟩ := (priceDisplay_iff _).mp hc
    exact ⟨a i,b i⟩
  sub := by
    rw [priceLP_points]
    intro c hc
    change Prices J.D J.γ J.z J.T c at hc
    exact (priceDisplay_iff _).mpr ⟨hc.lower,hc.upper,by rw [J.position]; exact hc.budget⟩

theorem nonempty : J.problem.P.points.Nonempty := by
  change (priceLP J.x J.T).points.Nonempty
  rw [priceLP_points]
  exact ⟨0,(priceDisplay_iff _).mpr ⟨le_rfl,fun _ ↦ zero_le_one,by simp⟩⟩

def probedata (c : Fractions J.m) := Value.pair J.src (.fractions c)

def allowed (c : Fractions J.m) :=
  toReal c.val ∈ (priceDisplay J.x.val J.T).feasible

def expensive (c : Fractions J.m) :=
  ∀ y, ¬CheapBinary J.D J.γ (toReal c.val) y

def qualifies (c : Fractions J.m) (out : Value) := J.problem.answers c.val out

theorem cheap {κ : Type} {F : Matrix κ (Fin J.n) ℝ} (hm : MassRows J.D F J.γ)
    {c : Fractions J.m} {y : Vec ℤ J.n}
    (h : CheapBinary J.D J.γ (toReal c.val) y) :
    J.qualifies c (.pair (.bit false) (.integerVector (J.D *ᵥ y))) := by
  have hs := CheapBinary.sound (ok := J.accept) (z := J.z) (T := J.T) h hm
  exact ⟨.inr (fun i ↦ ((J.D *ᵥ y) i : ℚ)),rfl,hs.1,hs.2⟩

theorem success {c : Fractions J.m} {v : Value} (h : J.accept v) :
    J.qualifies c (withResult v) := ⟨.inl v,rfl,h⟩

theorem failure {κ : Type} [Fintype κ] {F : Matrix κ (Fin J.n) ℝ} (hm : MassRows J.D F J.γ)
    (hz : InQ3 J.D F J.z) {L : Vec ℝ J.n →ₗ[ℝ] ℝ}
    (hl : ConePrice J.D L) (hlz : L J.z ≤ 2)
    (no : J.problem.S = ∅) (R : ℕ) (hR : WeightBoundAt R) (hT : R ≤ J.T ∨ Nat.card (Fin J.m) ≤ J.T) :
    ∃ y, InQ3 J.D F (realVec y) ∧ TargetResidue J.γ y ∧ L (realVec y) ≤ 1 := by
  apply hR.exists_target hm hz hl hlz hT
  rintro ⟨c,hc⟩
  have he : c ∈ J.problem.S := hc
  rw [no] at he
  exact he

variable {Ω : Type} {G : Ω → PriceJob}

def Fallback (G : Ω → PriceJob) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i c, (G i).allowed c → (G i).expensive c →
    Runs q d e (size ((G i).probedata c)) ((G i).probedata c) (G i).accept

theorem prepare (G : Ω → PriceJob) :
    Binary (fun i ↦ (G i).src) (fun i ↦ (G i).problem.source) := by
  have arg := Binary.arg (fun _ : Ω ↦ Seed.seed true) (fun i ↦ (G i).data)
  exact arg.pair (Binary.map arg.fst arg.snd fun _ h ↦
    Code.priceCode h.snd.snd.fst h.snd.snd.snd.fst.fst)

theorem inner_of_oracle (h : Problem.FractionOracle (fun i ↦ (G i).problem)) :
    Procedure (fun i ↦ (G i).src) (fun i ↦ (G i).problem.result) := by
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp
    (Problem.fractionSearch h (fun i ↦ priceLP_integer ..) (fun i ↦ (G i).pos)
      (fun i ↦ (G i).nonempty))
  exact Procedure.iff_binary.mpr ⟨v,(prepare G).seq hv,ok⟩

end PriceJob
end GroupOptimization.TrimodularIP

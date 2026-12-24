import TrimodularIP.SearchCode.Binary
import TrimodularIP.SearchCode.Projection
import TrimodularIP.Timing.Solve
import TrimodularIP.Algorithm.ChargedLabel

/-! # Reading optimal label solutions and checking for a cheap charged vector -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP IP Polyhedra Margin
open scoped Classical

namespace Label

def packed {n : ℕ} (o : Option (Vec ℤ n)) : Value :=
  .pair (.bit o.isSome) (.integerVector (o.getD 0))

variable {Ω : Type} {E : Env Ω} {m n K : Ω → ℕ}
    {P : ∀ i, Label (Fin (m i)) (n i)} {c : ∀ i, Fractions (m i)}
    {x : Ω → Value}

theorem packCode {o : ∀ i, Option (Vec ℤ (n i))}
    (hn : SP E (fun i ↦ .idx (n i))) (h : SP E (fun i ↦ .ipAnswer (asIP (o i)))) :
    SP E (fun i ↦ packed (o i)) := by
  have q : SP E (fun i ↦ .pair (.bit (o i).isSome)
      ((o i).elim (.bit false) (fun y ↦ .pair (.bit false) (.integerVector y)))) :=
    h.congr fun i ↦ by cases o i <;> rfl
  have z := (Run.no E).both (Margin.Code.zeroVector hn)
  have v : SP E (fun i ↦ .pair (.bit false) (.integerVector ((o i).getD 0))) := by
    refine (q.fst.holds.ite q.snd z).congr fun i ↦ ?_
    cases o i <;> simp [Value.integerVector]
    rfl
  exact q.fst.both v.snd

theorem optimizeBinary (seed : Binary x (fun _ ↦ Seed.seed true))
    (h : Binary x (fun i ↦ (P i).input (c i) (K i)))
    (hk : ∀ i, K i = 2 ∨ K i = 3) (hm : ∀ i, (P i).modulus = (K i : ℤ))
    (ht : ∀ i, (P i).D.IsTotallyUnimodular) :
    ∃ o : ∀ i, Option (Vec ℤ (n i)), Binary x (fun i ↦ packed (o i)) ∧
      ∀ i, (P i).Answer (toReal (c i).val) (o i) := by
  obtain ⟨v,hv,ok⟩ := optimizeAct (P := P) seed h hk hm ht
  choose o he ho using ok
  have out : Binary x (fun i ↦ .ipAnswer (asIP (o i))) := Program.actCongr hv he
  refine ⟨o,?_,ho⟩
  exact Binary.map seed (h.snd.snd.snd.fst.pair out) fun _ g ↦ packCode (o := o) g.fst.len g.snd

end Label

namespace Margin.Code

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {D : ∀ i, Mat ℤ (m i) (n i)} {c : ∀ i, Fractions (m i)}
    {γ : ∀ i, Vec ℤ (n i)} {x : Ω → Value}

theorem residueCode (j : ℤ) (hD : SP E (fun i ↦ .integerMatrix (D i)))
    (hγ : SP E (fun i ↦ .integerVector (γ i))) (hc : SP E (fun i ↦ .fractions (c i))) :
    SP E (fun i ↦ (innerLabel (D i) (γ i) j).input (c i) 3) := by
  have z : SP E (fun i ↦ (innerLabel (D i) (γ i) j).mask) := by
    exact hD.len.vec fun G _ _ ↦ (Run.no G).congr fun _ ↦ by simp [innerLabel]
  exact (Run.const E 3).both (hD.both (z.both (hγ.both ((Run.literalInt E j).both hc))))

theorem residueBinary (j : ℤ) (seed : Binary x (fun _ ↦ Seed.seed true))
    (hD : Binary x (fun i ↦ .integerMatrix (D i)))
    (hγ : Binary x (fun i ↦ .integerVector (γ i))) (hc : Binary x (fun i ↦ .fractions (c i)))
    (ht : ∀ i, (D i).IsTotallyUnimodular) :
    ∃ o : ∀ i, Option (Vec ℤ (n i)), Binary x (fun i ↦ Label.packed (o i)) ∧
      ∀ i, (innerLabel (D i) (γ i) j).Answer (toReal (c i).val) (o i) := by
  have raw := Binary.map seed (hD.pair (hγ.pair hc)) fun _ g ↦
    residueCode j g.fst g.snd.fst g.snd.snd
  exact Label.optimizeBinary (P := fun i ↦ innerLabel (D i) (γ i) j) seed raw
    (fun _ ↦ .inr rfl) (fun _ ↦ by norm_num [innerLabel]) ht

theorem halfCode {o : ∀ i, Option (Vec ℤ (n i))}
    (hD : SP E (fun i ↦ .integerMatrix (D i))) (hc : SP E (fun i ↦ .fractions (c i)))
    (ho : SP E (fun i ↦ Label.packed (o i))) :
    SP E (fun i ↦ Label.packed (belowHalf (D i) (toReal (c i).val) (o i))) := by
  have a : SP E (fun i ↦ .integerVector (D i *ᵥ (o i).getD 0)) := by
    refine (hD.mulVec ho.snd).congr fun i ↦ congrArg Value.rats ?_
    ext
    simp [mulVec,dotProduct]
  have b := hc.fractionValues.dot a
  have half : SP E (fun _ ↦ .rat (1/2)) :=
    (Run.oneQ E).divQ ((Run.oneQ E).addQ (.oneQ E) |>.congr fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have no : SP E (fun i ↦ Label.packed (none : Option (Vec ℤ (n i)))) := by
    refine ((Run.no E).both (zeroVector ho.snd.len)).congr fun i ↦ ?_
    simp [Label.packed,Value.integerVector]
    rfl
  refine ((half.leQ b).ite no ho).congr fun i ↦ ?_
  cases e : o i with
  | none => simp [belowHalf]
  | some y =>
    have he : ((c i).val ⬝ᵥ (fun j ↦ ((D i *ᵥ y) j : ℚ))) < 1/2 ↔
        toReal (c i).val ⬝ᵥ realVec (D i *ᵥ y) < 1/2 := by
      unfold toReal realVec
      simp only [dotProduct]
      rw [← Rat.cast_lt (K := ℝ) (p := _) (q := (1:ℚ)/2)]
      simp
    simp only [Option.getD_some,belowHalf,← he]
    split_ifs <;> first | rfl | linarith

theorem nonzeroCode {o p : ∀ i, Option (Vec ℤ (n i))}
    (hD : SP E (fun i ↦ .integerMatrix (D i))) (hc : SP E (fun i ↦ .fractions (c i)))
    (ho : SP E (fun i ↦ Label.packed (o i))) (hp : SP E (fun i ↦ Label.packed (p i))) :
    SP E (fun i ↦ Label.packed (nonzeroSearch (D i) (toReal (c i).val) (o i) (p i))) := by
  have a := halfCode hD hc ho
  have b := halfCode hD hc hp
  refine (a.fst.holds.ite a b).congr fun i ↦ ?_
  unfold nonzeroSearch
  cases belowHalf (D i) (toReal (c i).val) (o i) <;> rfl

theorem nonzeroBinary (seed : Binary x (fun _ ↦ Seed.seed true))
    (hD : Binary x (fun i ↦ .integerMatrix (D i)))
    (hγ : Binary x (fun i ↦ .integerVector (γ i))) (hc : Binary x (fun i ↦ .fractions (c i)))
    (ht : ∀ i, (D i).IsTotallyUnimodular) :
    ∃ o : ∀ i, Option (Vec ℤ (n i)), Binary x (fun i ↦ Label.packed (o i)) ∧
      ∀ i, match o i with
      | some y => CheapBinary (D i) (γ i) (toReal (c i).val) y
      | none => ∀ y, ¬CheapBinary (D i) (γ i) (toReal (c i).val) y := by
  obtain ⟨a,ha,oa⟩ := residueBinary 1 seed hD hγ hc ht
  obtain ⟨b,hb,ob⟩ := residueBinary 2 seed hD hγ hc ht
  refine ⟨fun i ↦ nonzeroSearch (D i) (toReal (c i).val) (a i) (b i),?_,
    fun i ↦ ?_⟩
  exact Binary.map seed ((hD.pair hc).pair (ha.pair hb)) fun _ g ↦
    nonzeroCode (o := a) (p := b) g.fst.fst g.fst.snd g.snd.fst g.snd.snd

  dsimp only
  have ht := nonzeroSearch_spec (oa i) (ob i)
  cases e : nonzeroSearch (D i) (toReal (c i).val) (a i) (b i) <;> rw [e] at ht <;> exact ht

end Margin.Code
end GroupOptimization.TrimodularIP

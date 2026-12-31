import GeneralDeltaIP.FarmExceptions.Encode

/-! # Solving the marked local queries and changing only successful boxes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Exc

open TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {s p n : Ω → ℕ} {g : ℕ}
  {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
  {γ : ∀ i j, Fin ((F i).N j) → (L i).G}
  {G : ∀ i, Guess (s i) (L i).G}

theorem replaceCode {E : Env Ω} {k : Ω → ℕ} {D : ∀ i, Site (n i) (k i)}
    {r : ∀ i, Site.Result (n i)} {P : Ω → Prop} [DecidablePred P]
    (ok : ∀ i, (r i).yes = true → (D i).I.Contains (r i).x)
    (data : SP E (fun i ↦ (D i).input))
    (active : SP E (fun i ↦ .bit (decide (P i))))
    (answer : SP E (fun i ↦ (r i).input)) :
    SP E (fun i ↦ ({ D i with I := fixed (D i) (r i) (P i) (ok i) } : Site _ _).input) := by
  have pin := active.conj answer.fst.holds
  have b := data.snd.snd.snd.snd
  have box : SP E (fun i ↦ (fixed (D i) (r i) (P i) (ok i)).input) := by
    refine (pin.ite (answer.snd.both answer.snd) b.fst).congr fun i ↦ ?_
    by_cases h : P i ∧ (r i).yes = true <;> simp [fixed,h,Box.input]
  exact data.fst.both (data.snd.fst.both (data.snd.snd.fst.both
    (data.snd.snd.snd.fst.both (box.both b.snd))))

theorem applyBranch (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)))
    (cmd : Binary src (fun i ↦ .vec (s i) (command (L i) (G i))))
    (hv : ∀ i, (F i).Valid) (ord : ∀ i, (L i).m ≤ g) :
    ∃ (r : ∀ i j, Site.Result ((F i).N j)) (ok : ∀ i, Answers (F i) (γ i) (G i) (r i)),
      Binary src (fun i ↦ ((F i).restrict (boxes (ok i))).input) := by
  let loc := fun i : Steps s ↦ Value.pair (src i.1) (.idx i.2.val)
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have one : Binary loc (fun _ ↦ Seed.seed true) := key.fst.seq (seed.pull Sigma.fst)
  have D : Binary loc (fun i ↦ ((F i.1).site i.2).input) :=
    Binary.map one ((key.fst.seq (data.snd.fst.pull Sigma.fst)).pair key.snd) fun _ x ↦
      x.fst.get (i := fun i ↦ i.2) x.snd
  have instruction : Binary loc (fun i ↦ command (L i.1) (G i.1) i.2) :=
    Binary.map one ((key.fst.seq (cmd.pull Sigma.fst)).pair key.snd) fun _ x ↦
      x.fst.get (i := fun i ↦ i.2) x.snd
  have marks : Binary loc (fun i ↦ .labels (L i.1).e (γ i.1 i.2)) :=
    Binary.map one ((key.fst.seq (tags.pull Sigma.fst)).pair key.snd) fun _ x ↦
      x.fst.get (i := fun i ↦ i.2) x.snd
  obtain ⟨r,run,cert⟩ := siteOracle (g := g)
    (D := fun i : Steps s ↦ (F i.1).site i.2) (h := fun i ↦ (G i.1).h i.2)
    (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1 i.2) (a := fun i ↦ (G i.1).a i.2)
    (bitData_iff.mpr one) (bitData_iff.mpr D) (bitData_iff.mpr instruction.snd.fst)
    (bitData_iff.mpr (key.fst.seq (lab.pull Sigma.fst))) (bitData_iff.mpr marks)
    (bitData_iff.mpr instruction.snd.snd) (fun i ↦ hv _ _) (fun i ↦ ord _)
  let wins := fun i j ↦ r ⟨i,j⟩
  have ok (i) : Answers (F i) (γ i) (G i) (wins i) := fun j ↦ cert ⟨i,j⟩
  have size : Binary src (fun i ↦ .idx (s i)) := Binary.map seed tags fun _ d ↦ d.len
  refine ⟨wins,ok,data.fst.pair (Binary.pair ?_ data.snd.snd)⟩
  refine Binary.tab (v := fun i j ↦ (((F i).restrict (boxes (ok i))).site j).input) size ?_
  refine Binary.map one (D.pair (instruction.fst.pair (bitData_iff.mp run))) fun _ x ↦ ?_
  exact replaceCode (D := fun i ↦ (F i.1).site i.2) (r := r)
    (P := fun i ↦ i.2 ∈ (G i.1).sites)
    (fun i e ↦ ((cert i).accepts e).1) x.fst x.snd.fst x.snd.snd

end Exc
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted

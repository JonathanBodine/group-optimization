import GeneralDeltaIP.PolynomialStable.Table

/-! # Testing a chosen pattern and recursing on the remaining graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem liftReply {n : ℕ} {G : Graph (Fin n)} {A : Finset (Fin n)}
    {L : Finset (Fin n) → Prop} {w : Fin n → ℤ} {a : Cut (Fin n)} {b : Reply (Fin n)}
    (inside : a.block ⊆ A) (part : a.chosen ⊆ a.block) (on : enabled G a)
    (opt : optimal G (rest G A a) (fun X => L (a.chosen ∪ X)) w b) :
    valid G A L (extend a.chosen b) ∧
      ∀ Y, accepts G A L Y → Y ∩ a.block = a.chosen → succeeds w (extend a.chosen b) Y := by
  have ext := (branchFacts inside part on.2).extend
  have restrict := (branchFacts inside part on.2).restrict
  have dec : (fun a b : Fin n ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [dec] at ext restrict
  constructor
  · intro ok
    obtain ⟨sub,ind,tag⟩ := opt.1 ok
    obtain ⟨ha,hi,_⟩ := ext b.chosen sub ind
    exact ⟨ha,hi,tag⟩
  intro Y hy eq
  obtain ⟨sub,ind⟩ := restrict Y hy.1 hy.2.1 eq
  have le : a.chosen ⊆ Y := eq ▸ inter_subset_left
  have tag : L (a.chosen ∪ (Y \ a.chosen)) := by rw [union_sdiff_of_subset le]; exact hy.2.2
  obtain ⟨ok,best⟩ := opt.2 _ ⟨sub,ind,tag⟩
  have dis := (ext b.chosen (opt.1 ok).1 (opt.1 ok).2.1).2.2
  refine ⟨ok,?_⟩
  change (∑ i ∈ Y, w i) ≤ ∑ i ∈ a.chosen ∪ b.chosen, w i
  rw [sum_union dis, add_comm, ← sum_sdiff le]
  exact add_le_add_left best _

theorem liftCode (code : SolveAt g d r) {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))))
    (ht : Tests src L) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) (r+1))
    (sound : ∀ i, (a i).block ⊆ A i ∧ Odd (G i) (a i).block ∧ (a i).chosen ⊆ (a i).block)
    (on : ∀ i, enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (b i) ∧
        ∀ Y, accepts (G i) (A i) (L i) Y → Y ∩ (a i).block = (a i).chosen →
          succeeds (w i) (b i) Y) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  have sub : Binary src (fun i ↦ input (G i) (rest (G i) (A i) (a i)) (w i)) := by
    refine Binary.map arg.fst (arg.pair data.snd) fun _ h ↦ ?_
    have graph := h.fst.snd.fst
    have region := remainderCode graph h.fst.snd.snd.fst h.snd.fst h.snd.snd
    exact h.fst.fst.both (graph.both (region.both h.fst.snd.snd.snd))
  obtain ⟨b,opt,out⟩ := code (bitData_iff.mpr sub) (ht.fixed arg.fst data.snd.snd)
    (fun i => (size i).fixed _) fun i ↦
    (branchFacts (sound i).1 (sound i).2.2 (on i).2).pack (pack i) (sound i).2.1
  refine ⟨fun i ↦ extend (a i).chosen (b i),
    fun i ↦ liftReply (sound i).1 (sound i).2.2 (on i) (opt i),?_⟩
  refine Binary.map arg.fst (data.snd.snd.pair (bitData_iff.mp out)) fun _ h ↦ ?_
  exact h.snd.fst.both (unionCode h.fst h.snd.snd)

theorem cutStep (code : SolveAt g d r) : OnCut g d (r+1) := by
  intro Ω src n G A L w a arg data ht size pack ok
  let C := fun i ↦ enabled (G i) (a i)
  have flag : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst (arg.snd.fst.pair data) fun _ x ↦ ?_
    exact (x.snd.fst.conj (independentCode (G := G) (P := fun i ↦ (a i).chosen)
      x.fst x.snd.snd.snd)).iff fun _ ↦ Iff.rfl
  let π := Subtype.val (p := C)
  let σ := Subtype.val (p := fun i ↦ ¬ C i)
  obtain ⟨b,hb,good⟩ := liftCode (L := fun i => L (π i)) code (arg.pull π) (data.pull π) (bitData_iff.mpr ((bitData_iff.mp ht).pull
    (fun i : Σ j, Finset (Fin (n (π j))) => ⟨π i.1,i.2⟩)) : Tests (fun i => src (π i)) (fun i => L (π i)))
    (fun i ↦ size i.1) (fun i ↦ pack i.1) (fun i ↦ ok i.1 i.property.1) (fun i ↦ i.property)
  obtain ⟨c,hc,bad⟩ := noneEnabled (L := fun i ↦ L (σ i)) (a := fun i ↦ a (σ i)) (arg.pull σ) (fun i ↦ i.property)
  let ans : ∀ i, Reply (Fin (n i)) := fun i ↦ if h : C i then b ⟨i,h⟩ else c ⟨i,h⟩
  refine ⟨ans,?_,Binary.split flag ?_ ?_⟩
  · intro i
    dsimp only [ans]
    split
    · next h =>
      exact ⟨(hb ⟨i,h⟩).1,fun Y hy same ↦ (hb ⟨i,h⟩).2 Y hy same.2⟩
    · next h => exact hc ⟨i,h⟩
  · exact good.congr fun i ↦ by dsimp only [ans]; rw [dite_eq_left i.property]
  exact bad.congr fun i ↦ by dsimp only [ans]; rw [dite_eq_right i.property]

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial

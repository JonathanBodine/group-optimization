import GeneralDeltaChallenges.Paper6Stable
import GeneralDeltaIP.PolynomialStable.Results
import GroupOptimization.Verifier.Lists

/-! # Label-independent enumeration of the stable-set search leaves

The earlier search can test a prescribed label while comparing replies.
Here the recursive calls retain all leaves. Neither their branching nor
their output uses a group, a labelling, or a label predicate. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shelf

open Finset Stable Stable.Polynomial GroupSFM GroupSFM.Machine TrimodularIP.Margin
open Stable.Labelled (agrees matchesPrice sound)
open scoped Classical

abbrev Sets (n : ℕ) := List (Finset (Fin n))

def enc {n : ℕ} (X : Sets n) : Value := .list (Numbering.fin n).bits X

def Includes (g d : ℕ) {n : ℕ} (G : Stable.Graph (Fin n)) (A : Finset (Fin n))
    (w : Fin n → ℤ) (P : Finset (Fin n) → Prop) (X : Sets n) :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (l : Finset (Fin n) → H) Y,
    Fintype.card H ≤ g → PolyHit.Degree d l → wins G A (tilt w) l Y → P Y → Y ∈ X

def Search (g d r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Stable.Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ},
    Binary src (fun i ↦ Stable.input (G i) (A i) (w i)) →
    (∀ i, Pack (G i) (A i) r) →
    ∃ X : ∀ i, Sets (n i), (∀ i, Includes g d (G i) (A i) (w i) (fun _ ↦ True) (X i)) ∧
      Binary src (fun i ↦ enc (X i))

def CutSearch (g d r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Stable.Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Cut (Fin (n i))},
    Binary src (fun i ↦ Stable.input (G i) (A i) (w i)) →
    Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) →
    (∀ i, Pack (G i) (A i) r) → (∀ i, sound (G i) (A i) (a i)) →
    ∃ X : ∀ i, Sets (n i), (∀ i, Includes g d (G i) (A i) (w i) (agrees (a i)) (X i)) ∧
      Binary src (fun i ↦ enc (X i))

variable {r g d : ℕ}

private theorem lift {n : ℕ} {G : Stable.Graph (Fin n)} {A : Finset (Fin n)}
    {w : Fin n → ℤ} {a : Cut (Fin n)} {X : Sets n}
    (sub : a.block ⊆ A) (part : a.chosen ⊆ a.block) (on : enabled G a)
    (hit : Includes g d G (rest G A a) w (fun _ ↦ True) X) :
    Includes g d G A w (agrees a) (X.map (a.chosen ∪ ·)) := by
  have ext := (branchFacts sub part on.2).extend
  have restY := (branchFacts sub part on.2).restrict
  have dec : (fun a b : Fin n ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [dec] at ext restY
  intro H add fin l Y size deg win agree
  have le : a.chosen ⊆ Y := agree.2 ▸ inter_subset_left
  have un := union_sdiff_of_subset le
  obtain ⟨subY,indY⟩ := restY Y win.1 win.2.1 agree.2
  refine List.mem_map.mpr ⟨Y \ a.chosen,hit _ _ size (deg.fixed a.chosen)
    ⟨subY,indY,?_⟩ trivial,un⟩
  intro Z subZ indZ tag
  change l (a.chosen ∪ Z) = l (a.chosen ∪ (Y \ a.chosen)) at tag
  rw [un] at tag
  obtain ⟨subU,indU,dis⟩ := ext Z subZ indZ
  have best := win.2.2 _ subU indU tag
  rw [sum_union dis, ← sum_sdiff le, add_comm] at best
  exact le_of_add_le_add_right best

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Stable.Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

private theorem liftCode (h : Search g d r) {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ Stable.input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))))
    (pack : ∀ i, Pack (G i) (A i) (r+1)) (leg : ∀ i, sound (G i) (A i) (a i))
    (on : ∀ i, enabled (G i) (a i)) :
    ∃ X : ∀ i, Sets (n i), (∀ i, Includes g d (G i) (A i) (w i) (agrees (a i)) (X i)) ∧
      Binary src (fun i ↦ enc (X i)) := by
  have sub : Binary src (fun i ↦ Stable.input (G i) (rest (G i) (A i) (a i)) (w i)) := by
    refine Binary.map arg.fst (arg.pair data.snd) fun _ v ↦ ?_
    have graph := v.fst.snd.fst
    have region := remainderCode graph v.fst.snd.snd.fst v.snd.fst v.snd.snd
    exact v.fst.fst.both (graph.both (region.both v.fst.snd.snd.snd))
  have ok := fun i ↦ leg i (on i).1
  obtain ⟨X,hX,code⟩ := h sub fun i ↦
    (branchFacts (ok i).1 (ok i).2.2 (on i).2).pack (pack i) (ok i).2.1
  refine ⟨fun i ↦ (X i).map ((a i).chosen ∪ ·),
    fun i ↦ lift (ok i).1 (ok i).2.2 (on i) (hX i),?_⟩
  refine Binary.map arg.fst (data.snd.snd.pair code) fun _ v ↦ ?_
  exact v.snd.listMap (f := fun i Y ↦ (a i).chosen ∪ Y)
    (d := fun i ↦ (Numbering.fin (n i)).bits) fun _ l y ↦ unionCode (v.fst.pull l) y

private theorem emptyCode (seed : Binary src (fun _ ↦ Seed.seed true)) :
    Binary src (fun i ↦ enc ([] : Sets (n i))) :=
  Binary.map seed seed fun D _ ↦ Run.nil D (fun i ↦ (Numbering.fin (n i)).bits)

theorem cutZero (g d : ℕ) : CutSearch g d 0 := by
  intro Ω src n G A w a arg _ pack ok
  refine ⟨fun _ ↦ [],?_,emptyCode arg.fst⟩
  intro i H add fin l Y size deg win agree
  obtain ⟨sub,odd,_⟩ := ok i agree.1
  exact (Pack.no_odd (Pack.mono (pack i) sub) odd).elim

theorem cutNext (h : Search g d r) : CutSearch g d (r+1) := by
  intro Ω src n G A w a arg data pack ok
  let C := fun i ↦ enabled (G i) (a i)
  have flag : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst (arg.snd.fst.pair data) fun _ x ↦ ?_
    exact (x.snd.fst.conj (independentCode (G := G) (P := fun i ↦ (a i).chosen)
      x.fst x.snd.snd.snd)).iff fun _ ↦ Iff.rfl
  let π := Subtype.val (p := C)
  let σ := Subtype.val (p := fun i ↦ ¬ C i)
  obtain ⟨X,hX,code⟩ := liftCode h (arg.pull π) (data.pull π)
    (fun i ↦ pack i.1) (fun i ↦ ok i.1) (fun i ↦ i.property)
  let R : ∀ i, Sets (n i) := fun i ↦ if c : C i then X ⟨i,c⟩ else []
  refine ⟨R,?_,Binary.split flag ?_ ?_⟩
  · intro i
    dsimp only [R]
    split
    · next c => exact hX ⟨i,c⟩
    next off =>
      intro H add fin l Y size deg win agree
      have sub : (a i).chosen ⊆ Y := agree.2 ▸ inter_subset_left
      exact (off ⟨agree.1,fun _ hu _ hv ↦ win.2.1 (sub hu) (sub hv)⟩).elim
  · exact code.congr fun i ↦ by dsimp only [R]; rw [dite_eq_left i.property]
  exact (emptyCode (n := fun i ↦ n (σ i)) (arg.fst.pull σ)).congr fun i ↦ by
    dsimp only [R]; rw [dite_eq_right i.property]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shelf

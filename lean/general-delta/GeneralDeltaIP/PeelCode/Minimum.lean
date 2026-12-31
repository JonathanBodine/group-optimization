import GeneralDeltaIP.PeelCode.Path

/-! # Selecting the amount sent on a path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω}

private theorem leastCode {X : Ω → Type} (L : ∀ i, Numbering (X i))
    (v : ∀ i, X i → ℤ) (m : Ω → ℤ)
    (data : SP E (fun i ↦ (L i).table fun x ↦ .rat (v i x)))
    (low : ∀ i x, m i ≤ v i x) (hit : ∀ i, ∃ x, v i x = m i) :
    SP E (fun i ↦ .rat (m i)) := by
  let a := fun i j ↦ v i ((L i).e j)
  let best := fun i j ↦ ∀ k, a i j ≤ a i k
  have attains (i) : ∃ j, a i j = m i := by
    obtain ⟨x, hx⟩ := hit i
    obtain ⟨j, rfl⟩ := (L i).e.surjective x
    exact ⟨j, hx⟩
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j, hj⟩ := attains i
    exact ⟨j, fun k ↦ hj.le.trans (low _ _)⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).congr fun i ↦ ?_
    obtain ⟨j, hj⟩ := attains i
    have eq : a i (pick (ex i)) = m i := le_antisymm ((pick_spec (ex i) j).trans hj.le) (low _ _)
    exact congrArg (fun z : ℤ ↦ Value.rat z) eq
  · intro _ l j
    refine (data.len.pull l).all (R := fun i k ↦ a i.1 i.2 ≤ a i.1 k) fun _ r k ↦ ?_
    have arr := data.pull (r.trans l)
    have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
    have two := arr.get (i := fun i ↦ i.2) k
    exact (one.leQ two).iff fun _ ↦ Int.cast_le

variable {V : Type}

private def clipped (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V))
    (e : Node V × Node V) : ℤ := if e ∈ D then min k (f e.1 e.2) else k

private theorem bounds (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V))
    (e : Node V × Node V) : amount k f D ≤ clipped k f D e := by
  have base : amount k f D ≤ k := min'_le _ _ (mem_insert_self _ _)
  unfold clipped
  split
  · next he => exact le_min base (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ he)))
  exact base

private theorem attains (z : V) (k : ℤ) (f : Node V → Node V → ℤ)
    (D : Finset (Node V × Node V)) : ∃ e, clipped k f D e = amount k f D := by
  have mem : amount k f D ∈ insert k (D.image fun e ↦ f e.1 e.2) := min'_mem _ _
  rcases mem_insert.mp mem with eq | rest
  · refine ⟨((z,false),(z,true)), le_antisymm ?_ (bounds k f D _)⟩
    rw [eq]
    unfold clipped
    split
    · exact min_le_left _ _
    exact le_rfl
  obtain ⟨e, he, eq⟩ := mem_image.mp rest
  exact ⟨e, le_antisymm (by rw [clipped, ite_eq_left he]; exact (min_le_right _ _).trans eq.le)
    (bounds k f D _)⟩

variable {n : Ω → ℕ} {k : Ω → ℤ}
    {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ}
    {D : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}

theorem amountCode (z : ∀ i, Fin (n i)) (load : SP E (fun i ↦ (Numbering.fin (n i)).node.loads (f i)))
    (edges : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (D i)))
    (base : SP E (fun i ↦ .rat (k i))) :
    SP E (fun i ↦ .rat (amount (k i) (f i) (D i))) := by
  let L := fun i ↦ (Numbering.fin (n i)).node
  refine leastCode (fun i ↦ (L i).prod (L i)) (fun i ↦ clipped (k i) (f i) (D i)) _
    ?_ (fun i ↦ bounds _ _ _) (fun i ↦ attains (z i) _ _ _)
  refine NumberLP.prodTable L L _ load.len ?_
  unfold Numbering.table
  refine load.len.vec fun _ l u ↦ (load.len.pull l).vec fun _ r v ↦ ?_
  have entry := ((load.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get (i := fun i ↦ i.2) v
  have edge := ((edges.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get (i := fun i ↦ i.2) v
  have b := base.pull (r.trans l)
  refine (edge.holds.ite (b.minQ entry) b).congr fun i ↦ ?_
  by_cases h : ((L i.1.1).e i.1.2, (L i.1.1).e i.2) ∈ D i.1.1
  all_goals simp [clipped, L] at h ⊢
  all_goals simp [h]

end GroupOptimization.GeneralDeltaIP.Stable.Peel

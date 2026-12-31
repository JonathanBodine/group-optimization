import GeneralDeltaIP.FlowSearch.Input

/-! # Selecting the first change at each table, including an empty path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP TrimodularIP.Margin Certificates

namespace Search

variable {G : Type} [AddCommGroup G] {g : ℕ} {Ω : Type} {F : Env Ω}
  {e : Fin g ≃ G} {J : Ω → Instance G} {m : Ω → ℕ}
  {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word}

def Earliest {n m : ℕ} (x : Fin n) (f : Fin m → Fin n) (v : Fin n) :=
  (v = x ∧ ∀ k, f k = x) ∨ (∃ k, f k ≠ x ∧ v = f k ∧ ∀ j, j < k → f j = x)

def value {J : Instance G} {m} (w : Fin m → J.Offer) (j : Fin m) : J.Word :=
  (w j).test.label (w j).child

omit [AddCommGroup G] in
theorem earliest_iff {J : Instance G} {m} (w : Fin m → J.Offer)
    (L : List (Fin m)) (i) (v : Fin (J.T i).size) :
    Earliest (J.x i) (fun k ↦ value w (L.get k) i) v ↔ v = retrieve w L i := by
  induction L with
  | nil => simp [Earliest,retrieve]
  | cons j L ih =>
    rw [retrieve,overlay]
    change _ ↔ v = if value w j i = J.x i then retrieve w L i else value w j i
    unfold Earliest at *
    by_cases h : value w j i = J.x i
    · simpa [Fin.forall_fin_succ,Fin.exists_fin_succ,h] using ih
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,h]

variable {n : Ω → ℕ} {x v : ∀ i, Fin (n i)} {f : ∀ i, Fin (m i) → Fin (n i)}

theorem isEarliest (base : SP F (fun i ↦ .idx (x i).val))
    (arr : SP F (fun i ↦ .vec (m i) fun j ↦ .idx (f i j).val))
    (key : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .bit (decide (Earliest (x i) (f i) (v i)))) := by
  have unchanged := arr.len.all (R := fun i k ↦ f i k = x i)
    fun _ l k ↦ ((arr.pull l).get (i := fun i ↦ i.2) k).eqFin (base.pull l)
  refine (((key.eqFin base).conj unchanged).disj (arr.len.any
    (R := fun i k ↦ f i k ≠ x i ∧ v i = f i k ∧ ∀ j, j < k → f i j = x i) ?_)).iff
    fun _ ↦ Iff.rfl
  intro _ l k
  have atK := (arr.pull l).get (i := fun i ↦ i.2) k
  refine (((atK.eqFin (base.pull l)).neg).conj (((key.pull l).eqFin atK).conj
    ((arr.len.pull l).all (R := fun (i : Steps m) j ↦ j < i.2 → f i.1 j = x i.1) ?_))).iff
    fun _ ↦ Iff.rfl
  intro _ u j
  have atJ := (arr.pull (u.trans l)).get (i := fun i ↦ i.2) j
  exact ((j.lt (k.pull u)).imp (atJ.eqFin (base.pull (u.trans l)))).iff fun _ ↦ Iff.rfl

variable {L : ∀ i, List (Fin (m i))} {k : ∀ i, Fin (J i).s}

omit [AddCommGroup G] in
theorem readOne (sz : SP F (fun i ↦ .idx ((J i).T (k i)).size))
    (base : SP F (fun i ↦ .idx ((J i).x (k i)).val))
    (offers : SP F (fun i ↦ .vec (m i) fun j ↦ (w i j).data e))
    (path : SP F (fun i ↦ .vec (L i).length fun j ↦ .idx ((L i).get j).val))
    (idx : SP F (fun i ↦ .idx (k i).val)) :
    SP F (fun i ↦ .idx (retrieve (w i) (L i) (k i)).val) := by
  let f := fun i j ↦ value (w i) ((L i).get j) (k i)
  have arr : SP F (fun i ↦ .vec (L i).length fun j ↦ .idx (f i j).val) := by
    refine path.len.vec fun _ l j ↦ ?_
    have u := (path.pull l).get (i := fun i ↦ i.2) j
    have offer := (offers.pull l).get (i := fun i ↦ (L i.1).get i.2) u
    exact offer.snd.snd.snd.snd.get (i := fun i ↦ k i.1) (idx.pull l)
  have ex (i) : ∃ v, Earliest ((J i).x (k i)) (f i) v :=
    ⟨_,(earliest_iff (w i) (L i) (k i) _).mpr rfl⟩
  have chosen := sz.selectIndex (R := fun i ↦ Earliest ((J i).x (k i)) (f i)) ex
    fun _ l j ↦ isEarliest (base.pull l) (arr.pull l) j
  exact chosen.congr fun i ↦ by rw [(earliest_iff (w i) (L i) (k i) _).mp (pick_spec (ex i))]

end Search

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

import GeneralDeltaChallenges.GridResponses

/-! # Partial sums and their records outside a window

A partial strand silent inside the window only needs a record of its
responses on the first terminals and one parity for each row type.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid.Bad

open Relations
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y W C S T : Set E}
    {P Q : Set (Set E)} {t : ℕ} {f : E → ℕ} {w : E → Bits E}
    {z : E → RowType t} {H : E → Set (RowType t)}
    {Z : Set (RowType t)} {σ : Set E → ℕ}

theorem union (x : Bits E) (dis : Disjoint S T) :
    response x (S ∪ T) = response x S + response x T := by
  unfold response
  rw [← Finset.sum_union (Set.disjoint_toFinset.mpr dis)]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext
  simp

theorem equal_on (x y : Bits E) (S : Set E) (eq : ∀ i ∈ S, x i = y i) :
    response x S = response y S :=
  Finset.sum_congr rfl (fun i hi ↦ eq i (Set.mem_toFinset.mp hi))

theorem after (tab : RowTable U X Y P t f w z H) {r : E} (hr : r ∈ ordinary X Y P)
    (sub : S ⊆ ⋃₀ P) (late : ∀ e ∈ S, f e < f r) : response (w r) S = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have mem := Set.mem_toFinset.mp he
  rw [tab.bit r hr e (sub mem),ite_eq_right]
  exact fun h ↦ (late e mem).not_gt h.1

theorem strand (laws : ResponseLaws) (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ P) : silent w W C := by
  obtain ⟨D,d,early⟩ := win.early
  intro r hr
  have before := after tab (win.rows hr) (Set.subset_sUnion_of_mem d) (early r hr)
  by_cases eq : C = D
  · exact eq.symm ▸ before
  have both := ((laws U _ _ _).2 tab.first tab.axes).mp
    (tab.bundle.pair C c D d eq) r (.inr (win.rows hr))
  rwa [union _ (tab.bundle.apart C c D d eq),before,add_zero] at both

def column (H : E → Set (RowType t)) (a : RowType t) : Bits E :=
  fun e ↦ if a ∈ H e then 1 else 0

def code (X : Set E) (w : E → Bits E) (H : E → Set (RowType t)) (S : Set E) :
    (X → ZMod 2) × (RowType t → ZMod 2) :=
  (fun r ↦ response (w r) S, fun a ↦ response (column H a) S)

theorem same (laws : ResponseLaws) (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (sub : S ⊆ ⋃₀ Q) (inc : T ⊆ ⋃₀ Q)
    (left : silent w W S) (right : silent w W T) (dis : Disjoint S T)
    (eq : code X w H S = code X w H T) : Dep U (S ∪ T) := by
  apply ((laws U _ _ _).2 tab.first tab.axes).mpr
  intro r hr
  rw [union _ dis]
  suffices response (w r) S = response (w r) T by
    rw [this]
    exact (by decide : ∀ b : ZMod 2, b+b = 0) _
  rcases hr with hx | ho
  · exact congrFun (congrArg Prod.fst eq) ⟨r,hx⟩
  by_cases inside : r ∈ W
  · rw [left r inside,right r inside]
  have qp := Set.sUnion_mono win.sub
  rcases win.before r ho inside with first | last
  · have agrees (e : E) (he : e ∈ ⋃₀ Q) : w r e = column H (z r) e := by
      simp only [tab.bit r ho e (qp he),column, first e he, true_and]
    rw [equal_on _ _ S (fun i hi ↦ agrees i (sub hi)),
        equal_on _ _ T (fun i hi ↦ agrees i (inc hi))]
    exact congrFun (congrArg Prod.snd eq) (z r)
  rw [after tab ho (sub.trans qp) (fun e he ↦ last e (sub he)),
    after tab ho (inc.trans qp) (fun e he ↦ last e (inc he))]

end GroupOptimization.GeneralDeltaIP.Grid.Bad

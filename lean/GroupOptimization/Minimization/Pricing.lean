import GroupOptimization.Minimization.Presentations

/-!
# Sampling the penalty using only legal value queries
-/

namespace GroupOptimization.GroupSFM.Machine

variable {Ω Ω' : Type*} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω} {n : Ω → ℕ}
variable {T : ∀ u, Table (Fin (n u))} {X : ∀ u, Finset (Fin (n u))}
variable {L : ∀ u, Finset (Finset (Fin (n u)))} {f : ∀ u, Finset (Fin (n u)) → ℚ}

/-- The legal domain need not be computed as part of an oracle call. -/
def Access (E : Env Ω) (L : ∀ u, Finset (Finset (Fin (n u))))
    (f : ∀ u, Finset (Fin (n u)) → ℚ) : Prop :=
  ∀ u, E.oracle u = ⟨n u, fun X ↦ X ∈ L u, f u⟩

theorem Access.pull (h : Access E L f) (l : Lift D E π) :
    Access D (fun i ↦ L (π i)) (fun i ↦ f (π i)) :=
  fun i ↦ (l.oracle i).trans (h (π i))

theorem Access.query (h : Access E L f) (hx : SP E (fun u ↦ .mask (X u)))
    (legal : ∀ u, X u ∈ L u) :
    Run E (fun u ↦ .rat (f u (X u))) (fun u B ↦ GroupOptimization.RationalTape.ratSize (f u (X u)) ≤ B) :=
  hx.ask h legal

theorem Access.batch (h : Access E L f) {xs : ∀ u, List (Finset (Fin (n u)))}
    (hx : SP E (fun u ↦ .list Value.mask (xs u))) (legal : ∀ u Y, Y ∈ xs u → Y ∈ L u) :
    SP E (fun u ↦ .list Value.rat ((xs u).map (f u))) := by
  refine hx.listMap (B := fun _ ↦ ℚ) (f := f) fun D l hi ↦ ?_
  exact ((h.pull l).query hi fun i ↦ legal i.1 _ (List.get_mem _ _)).forget

namespace Run

theorem cons {A : Ω → Type*} {e : ∀ u, A u → Value}
    {a : ∀ u, A u} {xs : ∀ u, List (A u)}
    (hx : SP E (fun u ↦ .list (e u) (xs u))) (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ .list (e u) (a u :: xs u)) :=
  (ha.singleton (e := e) (a := a) |>.append hx).congr fun _ ↦ by simp

theorem samples (ht : SP E (fun u ↦ .table (T u))) :
    SP E (fun u ↦ .list Value.mask ((T u).samples (List.finRange (n u)))) := by
  have vs := ht.fst.len.finRange
  have rows := vs.listMap (B := fun u ↦ Finset (Fin (n u))) (f := fun u ↦ (T u).row)
    (d := fun _ ↦ Value.mask) fun _ l hi ↦ (ht.pull l).row hi
  have low := vs.listMap (B := fun u ↦ Finset (Fin (n u)))
    (f := fun u v ↦ (T u).inside (((T u).row v).erase v)) (d := fun _ ↦ Value.mask)
    fun _ l hi ↦ (ht.pull l).inside (((ht.pull l).row hi).erase hi)
  exact ((rows.append low).cons (ht.inside ht.fst.len.univ)).cons ht.fst

variable {a b : Ω → ℚ}

theorem maxQ (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .rat (max (a u) (b u))) :=
  ((ha.leQ hb).ite hb ha).congr fun u ↦ by rw [max_def]; split <;> rfl

theorem absQ (ha : SP E (fun u ↦ .rat (a u))) : SP E (fun u ↦ .rat |a u|) :=
  (ha.maxQ ((zeroQ E).subQ ha)).congr fun u ↦ by simp only [zero_sub, abs_eq_max_neg]

theorem envelopeQ {xs : Ω → List ℚ} (h : SP E (fun u ↦ .list Value.rat (xs u))) :
    SP E (fun u ↦ .rat (envelope (xs u))) := by
  refine h.select (g := fun _ x ↦ .rat (envelope x)) (zeroQ E) ?_ ?_
  · intro _ a ys
    simp only [envelope]
    rcases le_total |a| (envelope ys) with he | he
    · exact .inl (by rw [max_eq_right he])
    · right
      rw [max_eq_left he]
      simp only [Value.words, Value.width]
      rcases le_total 0 a with ha | ha
      · simp [abs_of_nonneg ha]
      · simp [abs_of_nonpos ha, ratSize_neg]
  · exact fun _ _ _ _ ha hs ↦ ha.absQ.maxQ hs

end Run

theorem Access.price (h : Access E L f) (ht : SP E (fun u ↦ .table (T u)))
    (legal : ∀ u Y, Y ∈ (T u).samples (List.finRange (n u)) → Y ∈ L u) :
    SP E (fun u ↦ .rat ((T u).price (List.finRange (n u)) (f u))) :=
  (h.batch ht.samples legal).envelopeQ

end GroupOptimization.GroupSFM.Machine

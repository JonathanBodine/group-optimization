import GroupOptimization.Minimization.Seed.Tables

namespace GroupOptimization.GroupSFM.Machine.Seed

open GroupOptimization.RationalTape

/-- Keep the first nonzero answer, storing one of the replies themselves. -/
def pick (x y : ℚ) := if x = 0 then y else x

@[simp] theorem pick_eq_zero (x y : ℚ) : pick x y = 0 ↔ x = 0 ∧ y = 0 := by
  by_cases h : x = 0 <;> simp [pick, h]

variable {Ω : Type*} {E : Env Ω} {a b : Ω → ℚ}

abbrev Sample (E : Env Ω) (a : Ω → ℚ) :=
  Run E (fun u ↦ .rat (a u)) (fun u B ↦ ratSize (a u) ≤ B)

theorem Run.isZero (h : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .bit (decide (a u = 0))) :=
  (h.eqQ (h.subQ h)).iff fun _ ↦ by simp

theorem Run.pick (ha : Sample E a) (hb : Sample E b) :
    Sample E (fun u ↦ Seed.pick (a u) (b u)) := by
  refine (ha.pair hb).assign fun D _ h hp ↦ ?_
  have sel := h.fst.isZero.ite h.snd h.fst
  have sel' : SP D (fun u ↦ .rat (Seed.pick (a u) (b u))) :=
    sel.congr fun _ ↦ by simp [Seed.pick, apply_ite Value.rat]
  obtain ⟨p, t, he, hf, _⟩ := sel'
  refine ⟨p, t, he, hf, fun u B h ↦ ?_⟩
  obtain ⟨hx, hy⟩ := hp u B h.1
  dsimp only [Seed.pick]
  split <;> assumption

variable {n : ℕ}

/-- The scan starts at the two extreme members and visits the forced row
of each vertex and the interior after erasing that vertex. -/
def scan (T : Table (Fin n)) (f : Finset (Fin n) → ℚ) : ℕ → ℚ
  | 0 => pick (f T.base) (f (T.inside Finset.univ))
  | k+1 =>
    if h : k < n then
      let v : Fin n := ⟨k,h⟩
      pick (scan T f k) (pick (f (T.row v)) (f (T.inside ((T.row v).erase v))))
    else scan T f k

theorem scan_zero {T : Table (Fin n)} {f : Finset (Fin n) → ℚ} (h : scan T f n = 0) :
    Priced T f 0 := by
  have aux (k : ℕ) (hk : k ≤ n) (he : scan T f k = 0) :
      f T.base = 0 ∧ f (T.inside Finset.univ) = 0 ∧
      ∀ v : Fin n, v.val < k → f (T.row v) = 0 ∧ f (T.inside ((T.row v).erase v)) = 0 := by
    induction k with
    | zero =>
      simp only [scan, pick_eq_zero] at he
      exact ⟨he.1, he.2, fun _ e ↦ False.elim (Nat.not_lt_zero _ e)⟩
    | succ k ih =>
      rw [scan, dite_eq_left (show k < n from hk), pick_eq_zero, pick_eq_zero] at he
      obtain ⟨ha, hb, hc⟩ := ih (by omega) he.1
      refine ⟨ha, hb, fun v hv ↦ ?_⟩
      by_cases e : v.val = k
      · rw [Fin.ext (show v.val = (⟨k,hk⟩ : Fin n).val from e)]
        exact he.2
      · exact hc v (by omega)
  obtain ⟨a,b,c⟩ := aux n le_rfl h
  exact ⟨le_rfl, by simp [a], by simp [b], fun v ↦ by simp [(c v v.isLt).1],
    fun v ↦ by simp [(c v v.isLt).2]⟩

open GroupOptimization.Positive

theorem sample_optimum {T : Table (Fin n)} {f : Finset (Fin n) → ℚ}
    {L : Finset (Finset (Fin n))} (h : scan T f n = 0) (rep : Represents L T)
    (hr : UnionInterClosed L) (hf : SubmodularOn L f) :
    Answer L f (some (T.inside Finset.univ, f (T.inside Finset.univ))) := by
  have ht := rep.inside_mem hr Finset.univ
  refine ⟨⟨ht, fun _ hx ↦ ?_⟩, rfl⟩
  simpa [shifted] using (scan_zero h).antitone rep hr hf hx ht (rep.top hx)

theorem Run.scanRows {n : Ω → ℕ} {T : ∀ u, Table (Fin (n u))}
    {L : ∀ u, Finset (Finset (Fin (n u)))} {f : ∀ u, Finset (Fin (n u)) → ℚ}
    (ht : SP E (fun u ↦ .table (T u))) (rep : ∀ u, Represents (L u) (T u))
    (hr : ∀ u, UnionInterClosed (L u))
    (ho : ∀ u, E.oracle u = ⟨n u, fun X ↦ X ∈ L u, f u⟩) :
    Sample E (fun u ↦ scan (T u) (f u) (n u)) := by
  have init := (ht.fst.ask ho (fun u ↦ (rep u).base_mem)).pick
    ((ht.inside ht.fst.len.univ).ask ho fun u ↦ (rep u).inside_mem (hr u) _)
  let s := fun u k ↦ scan (T u) (f u) k
  refine ht.fst.len.loop (s := fun u k ↦ .rat (s u k)) (I := fun u k B ↦ ratSize (s u k) ≤ B)
    init ⟨.const 1, Small.budget (fun _ _ h ↦ h.2)⟩ ?_
  intro D l hi hs inv
  have hold : Sample D (fun i ↦ s i.1 i.2.val) := by
    obtain ⟨q, t, he, hf, _⟩ := hs
    exact ⟨q, t, he, hf, fun i B h ↦ inv i B h.1⟩
  have hrow := (ht.pull l).row hi
  have hor := fun i ↦ (l.oracle i).trans (ho i.1)
  have ha := hrow.ask hor fun i ↦ (rep i.1).row_mem i.2
  have hb := ((ht.pull l).inside (hrow.erase hi)).ask hor fun i ↦ (rep i.1).inside_mem (hr i.1) _
  have step := hold.pick (ha.pick hb)
  simpa only [s, scan, dite_eq_left (Fin.isLt _), Fin.eta] using step

end GroupOptimization.GroupSFM.Machine.Seed

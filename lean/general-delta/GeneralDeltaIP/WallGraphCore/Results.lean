import GeneralDeltaChallenges.WallGraphCore
import GeneralDeltaIP.WallGraphRim.Results
import GeneralDeltaIP.PerimeterBox.Results

/-! # Connectivity of a subdivided wall and its interior -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Subdivision GroupOptimization.GeneralDeltaIP.Wall Tracks

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}

/-- Each retained link needs only one retained end to attach its internal vertices. -/
theorem liftTied (W : Drawing a b X h) (A : Set V) (S : Set (Site h))
    (L : Set (Link h)) (sub : A ⊆ Set.range W.nodes)
    (sites : ∀ v, W.nodes (.inl v) ∈ A ↔ v ∈ S)
    (inner : ∀ i j, W.nodes (.inr ⟨i,j⟩) ∈ A ↔ i ∈ L)
    (both : ∀ i, lo h i ∈ S → hi h i ∈ S → i ∈ L)
    (one : ∀ i ∈ L, lo h i ∈ S ∨ hi h i ∈ S)
    (tied : BoxGrid.Tied (lo h) (hi h) S) : Tied a b X A := by
  intro w hw
  let read (v : Site h) := w (W.nodes (.inl v))
  have step (i : Link h) (j : Fin (W.d i + 1))
      (left : W.nodes (source (lo h) W.d ⟨i,j⟩) ∈ A)
      (right : W.nodes (target (hi h) W.d ⟨i,j⟩) ∈ A) :
      w (W.nodes (source (lo h) W.d ⟨i,j⟩)) = w (W.nodes (target (hi h) W.d ⟨i,j⟩)) :=
    hw _ left _ right ⟨_, W.sub _, W.reads _⟩
  have forward (i : Link h) (keep : i ∈ L) (left : lo h i ∈ S) (j : Fin (W.d i + 1)) :
      W.nodes (source (lo h) W.d ⟨i,j⟩) ∈ A ∧
        w (W.nodes (source (lo h) W.d ⟨i,j⟩)) = read (lo h i) := by
    induction j using Fin.induction with
    | zero => exact ⟨(sites _).mpr left, rfl⟩
    | succ j ih =>
      have mem := (inner i j).mpr keep
      have eq := step i j.castSucc ih.1 (by simpa only [target, Fin.lastCases_castSucc] using mem)
      exact ⟨mem, by simpa only [source, target, Fin.cases_succ, Fin.lastCases_castSucc]
        using eq.symm.trans ih.2⟩
  have backward (i : Link h) (keep : i ∈ L) (right : hi h i ∈ S) (j : Fin (W.d i + 1)) :
      W.nodes (target (hi h) W.d ⟨i,j⟩) ∈ A ∧
        w (W.nodes (target (hi h) W.d ⟨i,j⟩)) = read (hi h i) := by
    induction j using Fin.reverseInduction
    · simp only [target, Fin.lastCases_last]
      exact ⟨(sites _).mpr right, rfl⟩
    · rename_i j ih
      have mem := (inner i j).mpr keep
      have eq := step i j.succ mem ih.1
      simpa only [target, source, Fin.lastCases_castSucc, Fin.cases_succ] using
        And.intro mem (eq.trans ih.2)
  have constant := tied read (by
    intro i l r
    obtain ⟨mem, eq⟩ := forward i (both i l r) l (Fin.last _)
    have last := step i _ mem (by simpa only [target, Fin.lastCases_last] using (sites _).mpr r)
    simpa only [target, Fin.lastCases_last] using eq.symm.trans last)
  have anchor (x : V) (hx : x ∈ A) : ∃ v ∈ S, w x = read v := by
    obtain ⟨v | ⟨i,j⟩, rfl⟩ := sub hx
    · exact ⟨v, (sites v).mp hx, rfl⟩
    have keep := (inner i j).mp hx
    rcases one i keep with l | r
    · exact ⟨_, l, (forward i keep l j.succ).2⟩
    exact ⟨_, r, by simpa only [target, Fin.lastCases_castSucc] using
      (backward i keep r j.castSucc).2⟩
  intro x hx y hy
  obtain ⟨u, hu, eq⟩ := anchor x hx
  obtain ⟨v, hv, eq'⟩ := anchor y hy
  exact eq.trans ((constant u hu v hv).trans eq'.symm)

private theorem member (W : Drawing a b X h) (v : Tracks.Mark W.d) :
    W.nodes v ∈ core W ↔ v ∉ rim W.d := by
  constructor
  · exact fun h m ↦ h.2 ⟨_, m, rfl⟩
  intro off
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro ⟨u, hu, eq⟩
  exact off (W.vertices eq ▸ hu)

theorem coreTied : CoreTied := by
  intro M V a b X h W high _
  let S := Perimeter.box (col (r := h)) row 3 (2*h-2) 2 (h-1)
  have interior (v : Site h) : ¬ rimSite v ↔ v ∈ S := by
    have hv := (wallPoints h).1 v
    unfold Point at hv
    simp only [S, Perimeter.box, Set.mem_ofPred_eq, rimSite]
    omega
  constructor
  · obtain ⟨v, x, y⟩ := (wallPoints h).2.1 3 2 (by unfold Point; split_ifs <;> omega)
    refine ⟨_, (member W (.inl v)).mpr ((interior v).mpr ?_)⟩
    simp only [S, Perimeter.box, Set.mem_ofPred_eq]
    omega
  refine liftTied W _ S {i | ¬ rimLink i} (fun _ hx ↦ hx.1)
    (fun v ↦ (member W (.inl v)).trans (interior v)) (fun i j ↦ member W (.inr ⟨i,j⟩))
    ?_ ?_ (Perimeter.rectTied h 3 (2*h-2) 2 (h-1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · intro i left _
    have off := (interior _).mpr left
    simp only [Set.mem_ofPred_eq, rimLink]
    unfold rimSite at off
    tauto
  intro i keep
  have low := (wallPoints h).1 (lo h i)
  have up := (wallPoints h).1 (hi h i)
  unfold Point at low up
  change ¬ rimLink i at keep
  unfold rimLink at keep
  simp only [S, Perimeter.box, Set.mem_ofPred_eq]
  rcases (wallSteps h _ _).mp ⟨i, rfl, rfl⟩ with hor | vert <;> omega

theorem drawingTied : DrawingTied := by
  intro M V a b X h W high odd
  obtain ⟨v, hv, _⟩ := (corners h high odd).1 0
  refine ⟨⟨_, .inl v, (corners h high odd).2.1 0 v hv, rfl⟩, ?_⟩
  refine liftTied W _ Set.univ Set.univ le_rfl
    (fun _ ↦ iff_of_true (Set.mem_range_self _) trivial)
    (fun _ _ ↦ iff_of_true (Set.mem_range_self _) trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ ↦ .inl trivial) ?_
  have eq : (Set.univ : Set (Site h)) = Perimeter.box col row 1 (2*h) 1 h := by
    ext u
    obtain ⟨l, r, b, t, _⟩ := (wallPoints h).1 u
    exact iff_of_true trivial ⟨l, r, b, t⟩
  rw [eq]
  exact Perimeter.rectTied h 1 _ 1 _ le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl

end GroupOptimization.GeneralDeltaIP.WallGraph

import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.ShortFit

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

































theorem flatDividingSubwalls_aux_execute {r p t h : ℕ}
    (build : ∃ y, flatDividingSubwalls_aux_graphRun r y ∧
      ∀ i, flatAnswer i.H p t h (y i)) :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
      (H : Wall Γ (r+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p t h) := by
  obtain ⟨out,⟨q,code,c,d,e,run⟩,ok⟩ := build
  refine ⟨q,code,c,d,e,?_⟩
  intro u m Γ H full
  let i : flatDividingSubwalls_aux_inp r := ⟨u,m,Γ,H,full⟩
  obtain ⟨a,_,exec,calls,time,bits,ops,ram,rfl⟩ := run i
  exact ⟨a,_,exec,calls,time,bits,ops,ram,ok i⟩

section

open Shared Set
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (Mark col row)
open Shared.Subdivision (source target)

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}

-- Recover the elementary paths from the input's step list. At a
-- subdivision vertex the labels of the two incident steps must coincide.
abbrev flatDividingSubwalls_aux_tag (r : ℕ) := Option (Site r ⊕ Link r)

def flatDividingSubwalls_aux_tagOf {d : Link r → ℕ} : Mark d → flatDividingSubwalls_aux_tag r
  | .inl p => some (.inl p)
  | .inr z => some (.inr z.1)

def flatDividingSubwalls_aux_tags (M : WallGraph.Drawing G.tail G.head univ r) (v : U) :=
  if h : v ∈ range M.nodes then flatDividingSubwalls_aux_tagOf h.choose else none

theorem flatDividingSubwalls_aux_tagAt (z : Mark M.d) : flatDividingSubwalls_aux_tags M (M.nodes z) = flatDividingSubwalls_aux_tagOf z := by
  have h : M.nodes z ∈ range M.nodes := ⟨z,rfl⟩
  rw [flatDividingSubwalls_aux_tags,dite_eq_left h,M.vertices h.choose_spec]

theorem flatDividingSubwalls_aux_tagsNone (v : U) : flatDividingSubwalls_aux_tags M v = none ↔ v ∉ range M.nodes := by
  by_cases h : v ∈ range M.nodes
  · obtain ⟨z,rfl⟩ := h
    rw [flatDividingSubwalls_aux_tagAt,iff_false_intro (not_not.mpr (show M.nodes z ∈ range M.nodes from ⟨_,rfl⟩))]
    cases z <;> simp [flatDividingSubwalls_aux_tagOf]
  exact iff_of_true (by rw [flatDividingSubwalls_aux_tags,dite_eq_right h]) h

def flatDividingSubwalls_aux_original : flatDividingSubwalls_aux_tag r → Option (Site r)
  | some (.inl p) => some p
  | _ => none

def flatDividingSubwalls_aux_onLink (i : Link r) : flatDividingSubwalls_aux_tag r → Prop
  | some (.inl p) => p = lo r i ∨ p = hi r i
  | some (.inr e) => e = i
  | none => False

def flatDividingSubwalls_aux_both (x : U → flatDividingSubwalls_aux_tag r) (i : Link r) (u v : U) :=
  flatDividingSubwalls_aux_onLink i (x u) ∧ flatDividingSubwalls_aux_onLink i (x v)

theorem flatDividingSubwalls_aux_bothEnds {x : U → flatDividingSubwalls_aux_tag r} {i : Link r} {e : E} {a b : U}
    (s : G.joins e a b) :
    flatDividingSubwalls_aux_both x i (G.tail e) (G.head e) ↔ flatDividingSubwalls_aux_both x i a b := by
  rcases s with ⟨s,t⟩|⟨s,t⟩ <;> simp only [s,t,flatDividingSubwalls_aux_both,and_comm]

theorem flatDividingSubwalls_aux_known (i : Link r) (j : Fin (M.d i+1)) :
    flatDividingSubwalls_aux_both (flatDividingSubwalls_aux_tags M) i (G.tail (M.steps ⟨i,j⟩)) (G.head (M.steps ⟨i,j⟩)) := by
  rw [flatDividingSubwalls_aux_bothEnds (G := G) (M.reads _)]
  simp only [flatDividingSubwalls_aux_both,flatDividingSubwalls_aux_tagAt]
  constructor
  · cases j using Fin.cases <;> simp [source,flatDividingSubwalls_aux_tagOf,flatDividingSubwalls_aux_onLink]
  cases j using Fin.lastCases <;> simp [target,flatDividingSubwalls_aux_tagOf,flatDividingSubwalls_aux_onLink]

theorem flatDividingSubwalls_aux_onlyLink {i k : Link r}
    (a : lo r i = lo r k ∨ lo r i = hi r k)
    (b : hi r i = lo r k ∨ hi r i = hi r k) : i = k := by
  have ne := (WallGraph.simpleWall r).1.1 i
  apply (WallGraph.simpleWall r).1.2
  rcases a with a|a <;> rcases b with b|b <;> grind

private theorem flatDividingSubwalls_aux_linkOf {x : U → flatDividingSubwalls_aux_tag r}
    (orig : ∀ v, flatDividingSubwalls_aux_original (x v) = flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M v)) (i : Link r)
    (f : Fin (M.d i+1) → Link r)
    (cover : ∀ j, flatDividingSubwalls_aux_both x (f j) (G.tail (M.steps ⟨i,j⟩)) (G.head (M.steps ⟨i,j⟩))) :
    (∀ j, f j = i) ∧ ∀ j, x (M.nodes (.inr ⟨i,j⟩)) = some (.inr i) := by
  have ends (j) := (flatDividingSubwalls_aux_bothEnds (G := G) (M.reads ⟨i,j⟩)).mp (cover j)
  have mid (j : Fin (M.d i)) (k : Link r)
      (ok : flatDividingSubwalls_aux_onLink k (x (M.nodes (.inr ⟨i,j⟩)))) :
      x (M.nodes (.inr ⟨i,j⟩)) = some (.inr k) := by
    have eq := orig (M.nodes (.inr ⟨i,j⟩))
    rw [flatDividingSubwalls_aux_tagAt] at eq
    generalize x (M.nodes (.inr ⟨i,j⟩)) = z at *
    rcases z with _|(p|e) <;> simp_all only [flatDividingSubwalls_aux_original,flatDividingSubwalls_aux_tagOf,flatDividingSubwalls_aux_onLink,reduceCtorEq]
  have after (j : Fin (M.d i)) : x (M.nodes (.inr ⟨i,j⟩)) = some (.inr (f j.castSucc)) :=
    mid _ _ (by simpa [target] using (ends j.castSucc).2)
  have same (j) : f j = f 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h := mid j (f j.succ) (by simpa [source] using (ends j.succ).1)
      exact (Sum.inr.inj (Option.some.inj (h.symm.trans (after j)))).trans ih
  have first (p) : x (M.nodes (.inl p)) = some (.inl p) := by
    have eq := orig (M.nodes (.inl p))
    rw [flatDividingSubwalls_aux_tagAt] at eq
    generalize x (M.nodes (.inl p)) = z at *
    rcases z with _|(p|e) <;> simp_all only [flatDividingSubwalls_aux_original,flatDividingSubwalls_aux_tagOf,reduceCtorEq,
      Option.some.injEq]
  have link : i = f 0 := by
    apply flatDividingSubwalls_aux_onlyLink
    · simpa [source,first,flatDividingSubwalls_aux_onLink] using (ends 0).1
    simpa [target,first,flatDividingSubwalls_aux_onLink,same (Fin.last _)] using (ends (Fin.last _)).2
  exact ⟨fun j ↦ (same j).trans link.symm,fun j ↦ by rw [after,same,← link]⟩

end



section

open Shared Set
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (Mark col row)
open Shared.Subdivision (source target)

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}

theorem flatDividingSubwalls_aux_linkRead (i : Link r) (e : E) (he : e ∈ range M.steps) :
    flatDividingSubwalls_aux_both (flatDividingSubwalls_aux_tags M) i (G.tail e) (G.head e) ↔
      e ∈ range (fun j : Fin (M.d i+1) ↦ M.steps ⟨i,j⟩) := by
  constructor
  · obtain ⟨⟨k,j⟩,rfl⟩ := he
    intro h
    let f := fun l : Fin (M.d k+1) ↦ if l = j then i else k
    have cover (l) : flatDividingSubwalls_aux_both (flatDividingSubwalls_aux_tags M) (f l) (G.tail (M.steps ⟨k,l⟩))
        (G.head (M.steps ⟨k,l⟩)) := by
      by_cases a : l = j
      · subst l;simpa [f] using h
      simpa [f,a] using flatDividingSubwalls_aux_known (M := M) k l
    have eq : i = k := by simpa [f] using (flatDividingSubwalls_aux_linkOf (M := M) (x := flatDividingSubwalls_aux_tags M)
      (fun _ ↦ rfl) k f cover).1 j
    subst i
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  exact flatDividingSubwalls_aux_known i j

end

section

open Shared Set
open Shared.Wall (Site Link)
open Shared.Tracks (col row)

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} {H : Wall Γ r}
    {M : WallGraph.Drawing Γ.tail Γ.head univ r}

def flatDividingSubwalls_aux_xy {r : ℕ} : Option (Site r) → ℕ × ℕ
  | none => (0,0)
  | some p => (col p,Tracks.row p)

theorem flatDividingSubwalls_aux_xyInj : Function.Injective (flatDividingSubwalls_aux_xy (r := r)) := by
  rintro (_|p) (_|q) eq
  · rfl
  · have h : 1 ≤ col q := q.property.1
    simp [flatDividingSubwalls_aux_xy] at eq
    omega
  · have h : 1 ≤ col p := p.property.1
    simp [flatDividingSubwalls_aux_xy] at eq
    omega
  apply congrArg some
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))

def flatDividingSubwalls_aux_pairCode (a : ℕ × ℕ) : Value := .pair (.idx a.1) (.idx a.2)

theorem flatDividingSubwalls_aux_indexCoords (idx : flatDividingSubwalls_aux_index H M) :
    wallCode H = .pair (setCode H.steps) (.vec u fun v ↦
      flatDividingSubwalls_aux_pairCode (flatDividingSubwalls_aux_xy (flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M v)))) := by
  apply congrArg (Value.pair (setCode H.steps))
  apply congrArg (Value.vec u)
  funext v
  by_cases h : ∃ p, H.vertex p = v
  · rw [dite_eq_left h]
    have h' (p) : H.vertex p = v → flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M v) = some (idx.s.symm p) := by
      intro e
      rw [← e,← idx.s.apply_symm_apply p,← idx.nodes,flatDividingSubwalls_aux_tagAt]
      simp [flatDividingSubwalls_aux_original,flatDividingSubwalls_aux_tagOf]
    rw [h' _ h.choose_spec]
    have c := idx.coords (idx.s.symm h.choose)
    rw [idx.s.apply_symm_apply] at c
    rw [c];rfl
  rw [dite_eq_right h]
  have eq : flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M v) = none := by
    by_cases live : v ∈ range M.nodes
    · obtain ⟨p|⟨e,i⟩,rfl⟩ := live
      · exact (h ⟨_,(idx.nodes p).symm⟩).elim
      rw [flatDividingSubwalls_aux_tagAt];rfl
    rw [(flatDividingSubwalls_aux_tagsNone v).mpr live];rfl
  rw [eq];rfl

end

end GroupOptimization.DeltaModularIP.Disk
end

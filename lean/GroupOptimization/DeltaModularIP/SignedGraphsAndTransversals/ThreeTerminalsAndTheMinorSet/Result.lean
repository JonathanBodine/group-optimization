import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SubstitutingTerminalCoordinates
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSet.SignCorrect
import GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap
import GroupOptimization.DeltaModularIP.Shared.ChartReach

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace threeTerminalsAndTheMinorSet_aux_erase

open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_local threeTerminalsAndTheMinorSet_aux_normal
open threeTerminalsAndTheMinorSet_aux_ground
open graphicHostReduction_aux_construction

variable {n m v r d : ℕ}

def remove (v : ℕ) (j : Fin r) := j.val = v ∨ j.val = v+1

def lower (v : ℕ) (L : TerminalList r) : TerminalList r :=
  ⟨decide (L.grounded = true ∨ ∃ j, remove v j ∧ (L.sign j).isSome),
    fun j ↦ if remove v j then none else L.sign j⟩

private lemma count (v : ℕ) (L : TerminalList r) :
    terminalCount (lower v L) ≤ terminalCount L := by
  let s := univ.filter fun j ↦ (L.sign j).isSome
  let t := univ.filter fun j ↦ ((lower v L).sign j).isSome
  have sub : t ⊆ s := by
    intro j h
    by_cases hj : remove v j
    · simp [t,lower,hj] at h
    simpa [t,s,lower,hj] using h
  change t.card + (if (lower v L).grounded then 1 else 0) ≤
    s.card + (if L.grounded then 1 else 0)
  have h := card_le_card sub
  split
  · rename_i hg
    split
    · omega
    rename_i no
    obtain ⟨j,hj,he⟩ := (of_decide_eq_true hg).resolve_left no
    have lt := card_lt_card (show t ⊂ s from ⟨sub,fun back ↦ by
      have hh := back (show j ∈ s from mem_filter.mpr ⟨mem_univ _,he⟩)
      simp [t,lower,hj] at hh⟩)
    omega
  omega

private def erase (v : ℕ) (x : Fin r → ℤ) := fun j ↦ if remove v j then 0 else x j

private lemma listed (v : ℕ) (L : TerminalList r) (x) (hx : x ∈ L.entries) :
    erase v x ∈ (lower v L).entries := by
  rcases hx with ⟨g,rfl⟩|⟨j,s,h,rfl⟩
  · exact .inl ⟨by simp [lower,g],by ext; simp [erase]⟩
  by_cases rem : remove v j
  · refine .inl ⟨decide_eq_true (.inr ⟨j,rem,by simp [h]⟩),?_⟩
    ext u
    by_cases hu : u = j
    · subst u; simp [erase,rem]
    simp [erase,signedUnit,hu]
  refine .inr ⟨j,s,by simp [lower,rem,h],?_⟩
  ext u
  by_cases hu : u = j
  · subst u; simp [erase,rem]
  simp [erase,signedUnit,hu]

def restrictP (v : ℕ) (P : Matrix (Fin r) (Fin m) ℤ) (f : Fin n → Fin m) :=
  Matrix.of fun j e ↦ if remove v j then 0 else P j (f e)

lemma keep (v : ℕ) {M : Matrix (Fin d) (Fin m) ℤ} {P : Matrix (Fin r) (Fin m) ℤ}
    {L : Fin m → TerminalList r} (ok : Coherent M P L) (f : Fin n ↪ Fin m) :
    Coherent (M.submatrix id f) (restrictP v P f) (lower v ∘ L ∘ f) := by
  intro z hz j hj
  obtain ⟨w,hw,back,outside⟩ := lift_circuit M f hz
  have nw (i) (ne : z i ≠ 0) : w (f i) ≠ 0 := fun h ↦ ne ((congrFun back i).symm.trans h)
  obtain ⟨img,eq⟩ := ok w hw (f j) (nw j hj)
  refine ⟨?_,fun k hk ↦ congrArg (lower v) (eq _ (nw k hk))⟩
  have he : restrictP v P f *ᵥ z = erase v (P *ᵥ w) := by
    rw [absorption_aux_submul _ f _ outside,back]
    ext u
    by_cases h : remove v u <;> simp [erase,restrictP,mulVec,h]
  rw [he]
  rcases img with a|⟨x,hx,y,hy,a⟩
  · left; ext; simp [a,erase]
  refine .inr ⟨_,listed v _ _ hx,_,listed v _ _ hy,?_⟩
  ext u
  by_cases h : remove v u <;> simp [a,erase,h]

section

variable (D : Split n v) {V : TUBlocks (n+2+d)} {o : Fin V.m → Fin V.t}
    (h : Replaces (added D) V (owner D) o)

def old (n d : ℕ) : Fin n ↪ Fin (n+2+d) := (Fin.castAddEmb 2).trans (Fin.castAddEmb d)

end

abbrev finalSplit (v : ℕ) (V : TUBlocks (n+2+d)) (sys : System V) :=
  split (V.M.submatrix id (old n d)) (restrictP v V.P (old n d))
    (lower v ∘ (V.Λ ∘ ownerOf V sys) ∘ old n d) ((private_tu sys).submatrix _ _)
    (keep v (coherent sys _ (onPart V sys)) _)

private lemma small (v : ℕ) (V : TUBlocks (n+2+d)) (sys : System V)
    (le : ∀ i, terminalCount (V.Λ i) ≤ 3) (j) :
    terminalCount ((finalSplit (n := n) (d := d) v V sys).L j) ≤ 3 :=
  (count v _).trans (le _)

structure Input where
  n : ℕ
  S : TUBlocks n
  good : System S

namespace Input

variable (A : Input)

abbrev firstSplit := initial A.S A.good

abbrev hostData : Data :=
  ⟨A.n+2,added A.firstSplit,owner A.firstSplit,correct A.firstSplit,
    own A.firstSplit,ungrounded A.firstSplit⟩

def src : Value :=
  .pair (.idx A.n) (.pair (.integerMatrix A.S.M) (.pair (.integerMatrix A.S.P)
    (.vec A.S.t fun i ↦ .mask (A.S.part i))))

def size := A.n + A.S.m + A.S.v + A.S.t

end Input

structure Result (A : Input) where
  d : ℕ
  V : TUBlocks (A.n+2+d)
  o : Fin V.m → Fin V.t
  ok : Replaces A.hostData.S V A.hostData.o o
  spaces : HostSpaces A.hostData.S V

namespace Result

variable {A : Input} (R : Result A)

private def reply := Value.pair R.V.input (.vec R.V.m fun u ↦ .idx (R.o u).val)

abbrev D := finalSplit (n := A.n) (d := R.d) A.S.v R.V R.ok.1

abbrev parts := R.D.prepared (small (n := A.n) (d := R.d) A.S.v R.V R.ok.1 R.ok.2.2.1)

abbrev out := Prepared.out R.parts

abbrev desc := Prepared.desc R.parts

def answer := Value.pair R.out.input (.vec R.out.t fun i ↦ (R.desc i).output)

lemma charts : System R.out ∧ Charts R.out R.desc :=
  Prepared.correct R.parts R.D.disjoint R.D.cover

lemma vertices : A.S.v ≤ R.out.v := by
  obtain ⟨ι,_⟩ := R.ok.2.2.2.2
  have le : A.S.v+2 ≤ R.V.v := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ι ι.injective
  exact (Nat.le_add_right _ _).trans le

end Result
end threeTerminalsAndTheMinorSet_aux_erase

namespace threeTerminalsAndTheMinorSet_aux_code

open GroupSFM
open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_local threeTerminalsAndTheMinorSet_aux_normal
open threeTerminalsAndTheMinorSet_aux_signs
open threeTerminalsAndTheMinorSet_aux_ground threeTerminalsAndTheMinorSet_aux_erase
open Shared

variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {D : ∀ u, Split (n u) (v u)}

private lemma reach {i j : ∀ u, Fin (n u)} (h : SP E (fun u ↦ norm (D u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide ((D u).G.Reachable (i u) (j u)))) := by
  let B (u) : Approx.Block (Fin (n u)) := ⟨_,_,(D u).b,(D u).T,(D u).T⟩
  have eq (u) : Approx.chartGraph (B u).T (B u).I = (D u).G := by
    have rel : (fun x y ↦ ∃ a, x = (D u).b a ∧ y ∉ Set.range (D u).b ∧ (D u).T a y ≠ 0) =
        (fun x y ↦ y ∉ Set.range (D u).b ∧ ∃ a, (D u).b a = x ∧ (D u).T a y ≠ 0) := by
      funext x y
      exact propext ⟨fun ⟨a,e,l,r⟩ ↦ ⟨l,a,e.symm,r⟩,fun ⟨l,a,e,r⟩ ↦ ⟨a,e.symm,l,r⟩⟩
    exact congrArg SimpleGraph.fromRel rel
  refine (Approx.chartReach (X := fun u ↦ Fin (n u))
    (B := B) (e := fun _ ↦ Equiv.refl _) (x := i) (y := j)
    h.fst (h.snd.fst.both h.snd.snd.fst) hi hj).congr fun u ↦ ?_
  exact congrArg Value.bit (decide_eq_decide.mpr (show (Approx.chartGraph (B u).T (B u).I).Reachable (i u) (j u) ↔ _ by rw [eq]))

private lemma roots (h : SP E (fun u ↦ norm (D u))) :
    SP E (fun u ↦ .mask (D u).roots) := by
  refine h.fst.mask fun F f hi ↦ ?_
  refine ((h.fst.pull f).all (R := fun (u : Steps n) j ↦ (D u.1).G.Reachable u.2 j →
    u.2.val ≤ j.val) ?_).iff fun _ ↦ by simp [Split.roots]
  intro G g hj
  have a := reach (E := G) (D := fun u ↦ D u.1.1) (i := fun u ↦ u.1.2) (j := Sigma.snd)
    (h.pull (g.trans f)) (hi.pull g) hj
  exact ((a.neg (A := fun u ↦ (D u.1.1).G.Reachable u.1.2 u.2)).disj ((hi.pull g).le hj)).iff fun _ ↦ or_iff_not_imp_left.trans (by simp)

variable {i : ∀ u, Fin (D u).roots.card}

private lemma blockMask (h : SP E (fun u ↦ norm (D u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .mask ((D u).F (i u))) := by
  have a : SP E (fun u ↦ .idx ((D u).root (i u)).val) :=
    ((roots h).orderedIndices (fun _ ↦ rfl)).indexAt hi
  refine h.fst.mask fun F f hj ↦ ?_
  exact (reach (D := fun u ↦ D u.1) (i := fun u ↦ (D u.1).root (i u.1)) (j := Sigma.snd)
    (h.pull f) (a.pull f) hj).iff fun _ ↦ by simp [Split.F]

private lemma rowMask (h : SP E (fun u ↦ norm (D u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .mask ((D u).rows (i u))) := by
  have a := blockMask (i := i) h hi
  refine h.snd.fst.len.mask fun _ f hj ↦ ?_
  exact ((a.pull f).mem (i := fun u ↦ (D u.1).b u.2)
    ((h.snd.fst.pull f).indexAt hj)).iff fun _ ↦ by simp [Split.rows]

private lemma pos {a : ∀ u, Finset (Fin (n u))} {x : ∀ u, ↥(a u)}
    (ha : SP E (fun u ↦ .mask (a u))) (hx : SP E (fun u ↦ .idx (x u).val.val)) :
    SP E (fun u ↦ .idx (((a u).orderIsoOfFin rfl).symm (x u)).val) := by
  let R u j := (a u).orderEmbOfFin rfl j = (x u).val
  have ex (u) : ∃ j, R u j := ⟨_,congrArg Subtype.val
    (((a u).orderIsoOfFin rfl).apply_symm_apply (x u))⟩
  refine (ha.card.selectIndex ex ?_).congr fun u ↦ ?_
  · intro F l i
    exact (((ha.orderedIndices fun _ ↦ rfl).pull l).get (i := Sigma.snd) i).eqFin
      (hx.pull l)
  have eq : ((a u).orderIsoOfFin rfl) (Machine.pick (ex u)) = x u :=
    Subtype.ext (pick_spec (ex u))
  have ep := congrArg ((a u).orderIsoOfFin rfl).symm eq
  rw [OrderIso.symm_apply_apply] at ep
  rw [ep]

private structure Board (n v : ℕ) where
  F : Finset (Fin n)
  p : ℕ
  T : Matrix (Fin p) ↥F ℤ
  P : Matrix (Fin v) ↥F ℤ
  b : Fin p ↪ ↥F

namespace Board

section

variable {n v : ℕ} (B : Board n v)

private abbrev e := B.F.orderIsoOfFin rfl

private def data : Value :=
  .pair (.idx B.F.card) (.pair (.indices fun i ↦ (B.e.symm (B.b i)).val)
    (.pair (.integerMatrix (B.T.submatrix id B.e)) (.integerMatrix (B.P.submatrix id B.e))))

private def reaches (u : Fin v) (k : ℕ) (s : ℤˣ) :=
  univ.filter fun i ↦ hop B.T B.b B.P u k (B.e i) s

private def state (u : Fin v) (k : ℕ) : Value :=
  .pair (.mask (B.reaches u k 1)) (.mask (B.reaches u k (-1)))

end

variable {B : ∀ u, Board (n u) (v u)} {a w : ∀ u, Fin (v u)}
    {i j : ∀ u, Fin (B u).F.card} {k : Ω → ℕ}

private lemma free (h : SP E (fun u ↦ (B u).data)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide ((B u).e (i u) ∉ Set.range (B u).b))) := by
  refine (h.snd.fst.len.any (R := fun u r ↦ (B u).e.symm ((B u).b r) = i u) ?_).neg.iff
    fun u ↦ ?_
  · intro F f r
    exact ((h.snd.fst.pull f).get (i := Sigma.snd) r).eqFin (hi.pull f)
  simp only [Set.mem_range,OrderIso.symm_apply_eq]

private lemma Pcode (h : SP E (fun u ↦ (B u).data))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rat ((B u).P (a u) ((B u).e (i u)) : ℚ)) :=
  (h.snd.snd.snd.line ha).entry hi

private lemma unit (E : Env Ω) (s : ℤˣ) : SP E (fun _ ↦ .rat ((s : ℤ) : ℚ)) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa using Run.oneQ E
  simpa using (Run.oneQ E).negQ

private lemma start (s : ℤˣ) (h : SP E (fun u ↦ (B u).data))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .mask ((B u).reaches (a u) 0 s)) := by
  refine h.fst.mask fun F f hi ↦ ?_
  have l := free (E := F) (B := fun u ↦ B u.1) (i := Sigma.snd) (h.pull f) hi
  have r := Pcode (E := F) (B := fun u ↦ B u.1) (i := Sigma.snd) (a := fun u ↦ a u.1)
    (h.pull f) (ha.pull f) hi
  exact (l.conj (r.eqQ (unit F s))).iff fun _ ↦ by simp [reaches,hop]

private lemma step (s t : ℤˣ) (h : SP E (fun u ↦ (B u).data))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (Step (B u).T (B u).b ((B u).e (i u)) ((B u).e (j u)) s t))) := by
  unfold Step
  let R u (r : Fin (B u).p) :=
    let x := (B u).T r ((B u).e (i u))
    let y := (B u).T r ((B u).e (j u))
    x ≠ 0 ∧ y ≠ 0 ∧ x * s + y * t = 0
  refine ((free (i := j) h hj).conj (Q := fun _ _ ↦ True) (B := fun u ↦ ∃ r, R u r)
    (h.snd.snd.fst.len.any (R := R) ?_)).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro F f hr
  have l := (h.snd.snd.fst.pull f).line hr
  have x := l.entry (j := fun (u : Steps (fun u ↦ (B u).p)) ↦ i u.1) (hi.pull f)
  have y := l.entry (j := fun (u : Steps (fun u ↦ (B u).p)) ↦ j u.1) (hj.pull f)
  exact ((x.eqQ (Run.zeroQ F)).neg.conj ((y.eqQ (Run.zeroQ F)).neg.conj
    (((x.mulQ (unit F s)).addQ (y.mulQ (unit F t))).eqQ (Run.zeroQ F)))).iff fun _ ↦ by
      simp only [R,submatrix_apply,id_eq,
        ← Int.cast_mul,← Int.cast_add,Int.cast_eq_zero,ne_eq]

private lemma both {P : Ω → ℤˣ → Prop} [∀ u, DecidablePred (P u)]
    (test : ∀ s : ℤˣ, SP E (fun u ↦ .bit (decide (P u s)))) :
    SP E (fun u ↦ .bit (decide (∃ s, P u s))) := by
  refine ((test 1).disj (test (-1))).iff fun u ↦ ?_
  constructor
  · exact fun h ↦ h.elim (fun a ↦ ⟨_,a⟩) (fun a ↦ ⟨_,a⟩)
  rintro ⟨s,hs⟩
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact Or.inl hs
  exact Or.inr hs

private lemma read (s : ℤˣ) (hs : SP E (fun u ↦ (B u).state (a u) (k u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (hop (B u).T (B u).b (B u).P (a u) (k u) ((B u).e (i u)) s))) := by
  have hm : SP E (fun u ↦ .mask ((B u).reaches (a u) (k u) s)) := by
    rcases Int.units_eq_one_or s with rfl|rfl
    · exact hs.fst
    exact hs.snd
  exact (hm.mem (i := i) hi).iff fun _ ↦ by simp [reaches]

private lemma someColumn {P : ∀ u, ↥(B u).F → Prop} [∀ u, DecidablePred (P u)]
    (h : SP E (fun u ↦ (B u).data))
    (test : ∀ F : Env (Steps (fun u ↦ (B u).F.card)), Lift F E Sigma.fst →
      SP F (fun i ↦ .idx i.2.val) →
      SP F (fun i ↦ .bit (decide (P i.1 ((B i.1).e i.2))))) :
    SP E (fun u ↦ .bit (decide (∃ j, P u j))) := by
  refine (h.fst.any (R := fun u i ↦ P u ((B u).e i)) test).iff fun u ↦ ?_
  exact (B u).e.surjective.exists.symm

private lemma nextMask (t : ℤˣ) (h : SP E (fun u ↦ (B u).data))
    (hs : SP E (fun u ↦ (B u).state (a u) (k u))) :
    SP E (fun u ↦ .mask ((B u).reaches (a u) (k u+1) t)) := by
  refine h.fst.mask fun F f hj ↦ ?_
  let Z := Steps (fun u ↦ (B u).F.card)
  refine (someColumn (E := F) (B := fun u ↦ B u.1)
    (P := fun (u : Z) j ↦ ∃ s, hop (B u.1).T (B u.1).b (B u.1).P (a u.1) (k u.1) j s ∧
      Step (B u.1).T (B u.1).b j ((B u.1).e u.2) s t)
    (h.pull f) ?_).iff fun _ ↦ by simp [reaches,hop]
  intro G g hi
  refine both fun s ↦ ?_
  have l := read (E := G) (B := fun u ↦ B u.1.1) (i := Sigma.snd)
    (a := fun u ↦ a u.1.1) (k := fun u ↦ k u.1.1) s (hs.pull (g.trans f)) hi
  exact l.conj (step (E := G) (B := fun u ↦ B u.1.1) (i := Sigma.snd)
    (j := fun u ↦ u.1.2) s t (h.pull (g.trans f)) hi (hj.pull g))

private lemma states (h : SP E (fun u ↦ (B u).data)) (ha : SP E (fun u ↦ .idx (a u).val))
    (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ (B u).state (a u) (k u)) := by
  have store : Storage E k (fun u ↦ (B u).state (a u)) (fun _ _ _ ↦ True) := by
    have b := h.fst.idx_time
    have c := (b.add b).add (.const 1)
    constructor
    · simp only [state,Value.words,Value.mask_words]
      exact ((c.add c).add (.const 1)).pull Sigma.fst
    simp only [state,Value.width,Value.mask_width]
    exact .const 0
  refine hk.fold ((start 1 h ha).both (start (-1) h ha)) store ?_
  intro F f _ hs
  have run := fun s ↦ nextMask (E := F) (B := fun u ↦ B u.1) (a := fun u ↦ a u.1)
    (k := fun u ↦ u.2.val) s (h.pull f) hs
  exact (run 1).both (run (-1))

private lemma meets (positive : Bool) (h : SP E (fun u ↦ (B u).data))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hw : SP E (fun u ↦ .idx (w u).val))
    (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .bit (decide (∃ j s, hop (B u).T (B u).b (B u).P (a u) (k u) j s ∧
      (if positive then (s : ℤ) * (B u).P (w u) j = 1 else (B u).P (w u) j ≠ 0)))) := by
  have hs := states (a := a) h ha hk
  refine someColumn h fun F f hi ↦ both fun s ↦ ?_
  have l := read (E := F) (B := fun u ↦ B u.1) (a := fun u ↦ a u.1) (k := fun u ↦ k u.1)
    (i := Sigma.snd) s (hs.pull f) hi
  have r := Pcode (E := F) (B := fun u ↦ B u.1) (a := fun u ↦ w u.1) (i := Sigma.snd)
    (h.pull f) (hw.pull f) hi
  refine l.conj (Q := fun _ _ ↦ True) ?_
  cases positive
  · exact (r.eqQ (Run.zeroQ F)).neg.iff fun _ ↦ by simp
  exact (((unit F s).mulQ r).eqQ (Run.oneQ F)).iff fun _ ↦ by simp only [← Int.cast_mul,Int.cast_eq_one,ite_true]

private lemma signCode (h : SP E (fun u ↦ (B u).data))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hw : SP E (fun u ↦ .idx (w u).val)) :
    SP E (fun u ↦ .bit (decide (sign (B u).T (B u).b (B u).P (a u) (w u) = -1))) := by
  have hn : SP E (fun u ↦ .idx (Fintype.card ↥(B u).F)) :=
    h.fst.congr fun _ ↦ by simp
  let feat u (k : Fin (Fintype.card ↥(B u).F)) :=
    (∃ j s, hop (B u).T (B u).b (B u).P (a u) k.val j s ∧ (s : ℤ) * (B u).P (w u) j = 1) ∧
      ∀ l : Fin (Fintype.card ↥(B u).F), l < k →
        ∀ j s, hop (B u).T (B u).b (B u).P (a u) l.val j s → (B u).P (w u) j = 0
  refine (hn.any (R := feat) ?_).iff fun u ↦ ?_
  · intro F f hk
    have yes := meets (E := F) (B := fun u ↦ B u.1) (a := fun u ↦ a u.1)
      (w := fun u ↦ w u.1) true (h.pull f) (ha.pull f) (hw.pull f) hk
    unfold feat
    refine ((yes.iff (B := fun u ↦ ∃ j s, hop (B u.1).T (B u.1).b (B u.1).P
      (a u.1) u.2.val j s ∧ (s : ℤ) * (B u.1).P (w u.1) j = 1) fun _ ↦ by simp).conj
      ((hn.pull f).all (R := fun u l ↦ l < u.2 →
        ∀ j s, hop (B u.1).T (B u.1).b (B u.1).P (a u.1) l.val j s → (B u.1).P (w u.1) j = 0) ?_)).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
    intro G g hi
    have no := meets (E := G) (B := fun u ↦ B u.1.1) (a := fun u ↦ a u.1.1)
      (w := fun u ↦ w u.1.1) false (h.pull (g.trans f))
      (ha.pull (g.trans f)) (hw.pull (g.trans f)) hi
    refine ((hi.lt (hk.pull g)).conj no).neg.congr fun u ↦
      congrArg Value.bit (decide_eq_decide.mpr ?_)
    simp only [Bool.false_eq_true,ite_false]
    constructor
    · exact fun hn lt j s a ↦ by_contra fun ne ↦ hn ⟨lt,j,s,a,ne⟩
    exact fun hz ⟨lt,j,s,a,ne⟩ ↦ ne (hz lt j s a)
  unfold feat sign
  split
  · exact iff_of_true (by assumption) rfl
  exact iff_of_false (by assumption) (by decide)

private lemma activeRow (h : SP E (fun u ↦ (B u).data))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .bit (decide (∃ j, (B u).P (a u) j ≠ 0))) := by
  refine someColumn h fun F f hi ↦ ?_
  have r := Pcode (E := F) (B := fun u ↦ B u.1) (a := fun u ↦ a u.1) (i := Sigma.snd)
    (h.pull f) (ha.pull f) hi
  exact (r.eqQ (Run.zeroQ F)).neg.iff fun _ ↦ by simp

private lemma anchor (h : SP E (fun u ↦ (B u).data))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .bit (decide (first (B u).P (a u)))) := by
  unfold first
  refine ((activeRow (a := a) h ha).conj (h.snd.snd.snd.len.all
    (R := fun u w ↦ w < a u → ∀ e, (B u).P w e = 0) ?_)).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro F f hj
  have act := activeRow (E := F) (B := fun u ↦ B u.1) (a := Sigma.snd) (h.pull f) hj
  refine ((hj.lt (ha.pull f)).conj act).neg.congr fun u ↦
    congrArg Value.bit (decide_eq_decide.mpr ?_)
  exact ⟨fun hn lt e ↦ by_contra fun ne ↦ hn ⟨lt,e,ne⟩,
    fun hz ⟨lt,j,ne⟩ ↦ ne (hz lt j)⟩

private def raw {n v} (B : Board n v) : TerminalList v :=
  ⟨true,fun w ↦ some (if ∃ a, first B.P a ∧ a ≠ w ∧ sign B.T B.b B.P a w = -1
    then -1 else 1)⟩

private lemma rawCode (h : SP E (fun u ↦ (B u).data)) :
    SP E (fun u ↦ (B u).raw.input) := by
  refine (Run.yes E).both (h.snd.snd.snd.len.vec fun F f hw ↦ (Run.yes F).both (Q := fun _ _ ↦ True) ?_)
  refine ((h.snd.snd.snd.len.pull f).any (R := fun u j ↦
    first (B u.1).P j ∧ j ≠ u.2 ∧ sign (B u.1).T (B u.1).b (B u.1).P j u.2 = -1)
    ?_).iff fun u ↦ ?_
  · intro G g ha
    have l := anchor (E := G) (B := fun u ↦ B u.1.1) (a := Sigma.snd)
      (h.pull (g.trans f)) ha
    have r := signCode (E := G) (B := fun u ↦ B u.1.1) (a := Sigma.snd)
      (w := fun u ↦ u.1.2) (h.pull (g.trans f)) ha (hw.pull g)
    exact l.conj ((ha.eqFin (hw.pull g)).neg.conj r)
  simp only [raw,Option.some.injEq]
  split
  · exact iff_of_true (by assumption) rfl
  exact iff_of_false (by assumption) (by decide)

end Board

section

variable {L : ∀ u, TerminalList (v u)} {a : ∀ u, Fin (v u)} {x : ∀ u, Fin (v u) → ℤ}

private lemma epsNeg (h : SP E (fun u ↦ (L u).input))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .bit (decide (ε (L u) (a u) = -1))) := by
  refine (h.snd.get (i := a) ha).snd.iff fun u ↦ ?_
  unfold ε
  cases (L u).sign (a u) <;> simp

lemma epsInt (h : SP E (fun u ↦ (L u).input))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .rat ((ε (L u) (a u) : ℤ) : ℚ)) := by
  refine ((epsNeg (a := a) h ha).iteQ (Run.oneQ E).negQ (Run.oneQ E)).congr fun u ↦ ?_
  rcases Int.units_eq_one_or (ε (L u) (a u)) with e|e <;> simp [e]

private lemma sum (h : SP E (fun u ↦ (L u).input))
    (hx : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .rat (missing (L u) (x u) : ℚ)) := by
  refine (h.snd.len.sumQ (x := fun u j ↦ ((ε (L u) j : ℤ) : ℚ) * x u j) ?_).negQ.congr
    fun u ↦ by simp [missing]
  intro F f hj
  exact (epsInt (E := F) (L := fun u ↦ L u.1) (a := Sigma.snd) (h.pull f) hj).mulQ
    ((hx.pull f).get (i := Sigma.snd) hj)

end

namespace Board

variable {B : ∀ u, Board (n u) (v u)} {L : ∀ u, TerminalList (v u)}
    {i : ∀ u, Fin (B u).F.card} {a : ∀ u, Fin (v u)}

private lemma col (h : SP E (fun u ↦ (B u).data)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .integerVector ((B u).P.col ((B u).e (i u)))) := by
  refine h.snd.snd.snd.len.vector fun F f hj ↦ ?_
  exact Pcode (E := F) (B := fun u ↦ B u.1) (i := fun u ↦ i u.1) (a := Sigma.snd)
    (h.pull f) hj (hi.pull f)

private lemma ground (h : SP E (fun u ↦ (B u).data))
    (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .bit (decide (active (B u).P (L u) none))) := by
  refine (someColumn (P := fun u j ↦ coeff (L u) none ((overQ (B u).P).col j) ≠ 0)
    h ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro F f hj
  have x := col (E := F) (B := fun u ↦ B u.1) (i := Sigma.snd) (h.pull f) hj
  have sm := threeTerminalsAndTheMinorSet_aux_code.sum (E := F) (L := fun u ↦ L u.1)
    (x := fun u ↦ (B u.1).P.col ((B u.1).e u.2)) (hl.pull f) x
  exact (sm.eqQ (Run.zeroQ F)).neg.iff fun u ↦ by
    rw [show missing (L u.1) ((B u.1).P.col ((B u.1).e u.2)) =
        coord (L u.1) none ((B u.1).P.col ((B u.1).e u.2)) from rfl,coord_cast]
    exact Iff.rfl

private lemma activeCode (h : SP E (fun u ↦ (B u).data))
    (L : ∀ u, TerminalList (v u)) (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .bit (decide (active (B u).P (L u) (some (a u))))) := by
  refine (activeRow (a := a) h ha).iff fun u ↦ ?_
  simp [active,coeff,overQ,(ε (L u) (a u)).ne_zero]

private lemma trimCode (h : SP E (fun u ↦ (B u).data))
    (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ (trim (B u).P (L u)).input) := by
  refine (ground h hl).both (hl.snd.len.vec fun F f ha ↦ ?_)
  have act := activeCode (E := F) (B := fun u ↦ B u.1) (a := Sigma.snd)
    (h.pull f) (fun u ↦ L u.1) ha
  have neg := epsNeg (E := F) (L := fun u ↦ L u.1) (a := Sigma.snd) (hl.pull f) ha
  refine (act.congr ?_).both ((act.conj neg).iff ?_)
  · intro u
    simp [trim,apply_ite Option.isSome]
  intro u
  by_cases g : active (B u.1).P (L u.1) (some u.2) <;> simp [trim,g]

private lemma familyCode (h : SP E (fun u ↦ (B u).data)) :
    SP E (fun u ↦ (recover (B u).T (B u).b (B u).P).input) :=
  trimCode (L := fun u ↦ (B u).raw) h (rawCode h)

end Board

private abbrev board {n v} (D : Split n v) (i : Fin D.roots.card) : Board n v :=
  ⟨D.F i,_,D.localT i,D.localP i,D.basis i⟩

private lemma localData (h : SP E (fun u ↦ norm (D u))) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ (board (D u) (i u)).data) := by
  have mask := blockMask (i := i) h hi
  have cols := mask.orderedIndices fun _ ↦ rfl
  have rows := (rowMask (i := i) h hi).orderedIndices fun _ ↦ rfl
  refine mask.card.both ((rows.len.vec ?_).both
    (((h.snd.snd.fst.pickRows rows).pickColumns cols).both (h.snd.snd.snd.pickColumns cols)))
  intro F f hj
  exact pos (E := F) (x := fun u ↦ (D u.1).basis (i u.1) u.2)
    (mask.pull f) ((h.snd.fst.pull f).get (i := fun u ↦ (D u.1).pick (i u.1) u.2)
      ((rows.pull f).get (i := Sigma.snd) hj))

section

variable {a : ∀ u, Fin (n u)} {L : ∀ u, TerminalList (v u)}

private lemma find (h : SP E (fun u ↦ norm (D u))) (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .idx (which (D u) (a u)).val) := by
  refine ((roots h).card.selectIndex (R := fun u j ↦ a u ∈ (D u).F j)
    (fun u ↦ (D u).cover (a u)) ?_).congr fun u ↦ ?_
  · intro F f hi
    exact (blockMask (E := F) (D := fun u ↦ D u.1) (i := Sigma.snd) (h.pull f) hi).mem
      (i := fun (u : Steps (fun u ↦ (D u).roots.card)) ↦ a u.1) (ha.pull f)
  rw [which_eq (D u) (pick_spec ((D u).cover (a u)))]

private lemma localList (h : SP E (fun u ↦ norm (D u))) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ (family (D u) (i u)).input) :=
  Board.familyCode (B := fun u ↦ board (D u) (i u)) (localData (i := i) h hi)

private lemma two {x : Ω → Fin 2 → Value} (a : SP E (fun u ↦ x u 0)) (b : SP E (fun u ↦ x u 1)) :
    SP E (fun u ↦ .vec 2 (x u)) := by
  refine (Run.const E 2).vec fun F f j ↦ ?_
  refine ((j.eq (Run.zero F)).ite (a.pull f) (b.pull f)).congr ?_
  rintro ⟨u,j⟩
  fin_cases j <;> rfl

private lemma pad {x : ∀ u, Fin (n u+2) → Value}
    (old : SP E (fun u ↦ .vec (n u) fun i ↦ x u (Fin.castAdd 2 i)))
    (a : SP E (fun u ↦ x u (Fin.natAdd (n u) 0)))
    (b : SP E (fun u ↦ x u (Fin.natAdd (n u) 1))) :
    SP E (fun u ↦ .vec (n u+2) (x u)) := by
  refine (old.appendArray (two (x := fun u i ↦ x u (Fin.natAdd (n u) i)) a b)).congr
    fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp

private lemma raiseList (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ (up (L u)).input) := by
  refine (Run.no E).both (pad (n := v) ?_ ?_ ?_)
  · refine hl.snd.congr fun u ↦ congrArg (Value.vec _) ?_
    funext i; simp [up]
  · refine (hl.fst.both (Run.no E)).congr fun u ↦ ?_
    cases g : (L u).grounded <;> simp [up,g]
  exact ((Run.no E).both (Run.no E)).congr fun _ ↦ by simp [up]

private lemma extraLists (i : Fin 2) (hv : SP E (fun u ↦ .idx (v u))) :
    SP E (fun u ↦ (extraList (v u) i).input) := by
  refine (Run.no E).both (pad (n := v) ?_ ?_ ?_)
  · refine (hv.vec (x := fun _ _ ↦ .pair (.bit false) (.bit false))
      fun F _ _ ↦ (Run.no F).both (Run.no F)).congr fun u ↦ congrArg (Value.vec _) ?_
    funext j; simp [extraList]
  · exact ((Run.yes E).both (Run.no E)).congr fun _ ↦ by simp [extraList]
  fin_cases i
  · exact ((Run.yes E).both (Run.yes E)).congr fun _ ↦ by simp [extraList,extraSign]
  exact ((Run.yes E).both (Run.no E)).congr fun _ ↦ by simp [extraList,extraSign]

private lemma newMask (hn : SP E (fun u ↦ .idx (n u))) (i : Fin 2) :
    SP E (fun u ↦ .mask ({Fin.natAdd (n u) i} : Finset (Fin (n u+2)))) := by
  refine (hn.add (Run.const E 2)).mask fun F f hj ↦ ?_
  exact (hj.eq ((hn.pull f).add (Run.const F i.val))).iff fun u ↦ by simp [Fin.ext_iff]

private lemma oldMask {s : ∀ u, Finset (Fin (n u))}
    (hs : SP E (fun u ↦ .mask (s u))) :
    SP E (fun u ↦ .mask ((s u).image (Fin.castAdd 2))) := by
  refine pad (n := n) ?_ ?_ ?_
  · refine hs.congr fun u ↦ congrArg (Value.vec _) ?_
    funext j; simp
  · exact (Run.no E).congr fun _ ↦ by simp
  exact (Run.no E).congr fun _ ↦ by simp

private lemma blocks (h : SP E (fun u ↦ norm (D u))) :
    SP E (fun u ↦ .vec (added (D u)).t fun j ↦ .pair (.mask ((added (D u)).part j))
      ((added (D u)).Λ j).input) := by
  refine pad (n := fun u ↦ (D u).roots.card) ?_ ?_ ?_
  · refine (roots h).card.vec fun F f hj ↦ ?_
    have l := blockMask (E := F) (D := fun u ↦ D u.1) (i := Sigma.snd) (h.pull f) hj
    have r := localList (E := F) (D := fun u ↦ D u.1) (i := Sigma.snd) (h.pull f) hj
    exact ((oldMask l).both (raiseList r)).congr fun _ ↦ by simp [added]
  · exact ((newMask h.fst 0).both (extraLists 0 h.snd.snd.snd.len)).congr fun _ ↦ by simp [added]
  exact ((newMask h.fst 1).both (extraLists 1 h.snd.snd.snd.len)).congr fun _ ↦ by simp [added]

end

private lemma addM (h : SP E (fun u ↦ norm (D u))) :
    SP E (fun u ↦ .integerMatrix (added (D u)).M) := by
  refine h.snd.fst.len.vec fun F f hi ↦ pad (E := F) (n := fun u ↦ n u.1) ?_ ?_ ?_
  · refine ((h.snd.snd.fst.pull f).get (i := Sigma.snd) hi).congr
      fun u ↦ congrArg (Value.vec _) ?_
    funext j; simp
  · exact (Run.zeroQ F).congr fun _ ↦ by simp
  exact (Run.zeroQ F).congr fun _ ↦ by simp

private lemma addP (h : SP E (fun u ↦ norm (D u))) :
    SP E (fun u ↦ .integerMatrix (added (D u)).P) := by
  refine pad (n := v) ?_ ?_ ?_
  · refine h.snd.snd.snd.len.vec fun F f hi ↦ pad (E := F) (n := fun u ↦ n u.1) ?_ ?_ ?_
    · refine ((h.snd.snd.snd.pull f).get (i := Sigma.snd) hi).congr
        fun u ↦ congrArg (Value.vec _) ?_
      funext j; simp [exportCol,Matrix.col]
    · exact (Run.zeroQ F).congr fun _ ↦ by simp [extra,signedUnit]
    exact (Run.zeroQ F).congr fun _ ↦ by simp [extra,signedUnit]
  · refine pad (n := n) (h.fst.vec ?_) ?_ ?_
    · intro F f hj
      have hi := find (E := F) (D := fun u ↦ D u.1) (a := Sigma.snd) (h.pull f) hj
      have l := localList (E := F) (D := fun u ↦ D u.1) (i := fun u ↦ which (D u.1) u.2)
        (h.pull f) hi
      have x : SP F (fun u ↦ .integerVector ((D u.1).P.col u.2)) :=
        (h.snd.snd.snd.len.pull f).vector fun G g ha ↦
          ((h.snd.snd.snd.pull (g.trans f)).get (i := Sigma.snd) ha).get
            (i := fun u ↦ u.1.2) (hj.pull g)
      exact (threeTerminalsAndTheMinorSet_aux_code.sum (E := F) (x := fun u ↦ (D u.1).P.col u.2)
        l x).congr fun _ ↦ by simp [exportCol]
    · exact (Run.oneQ E).congr fun _ ↦ by simp [extra,signedUnit]
    exact (Run.oneQ E).congr fun _ ↦ by simp [extra,signedUnit]
  refine pad (n := n) (h.fst.vec ?_) ?_ ?_
  · intro F _ _
    exact (Run.zeroQ F).congr fun _ ↦ by simp [exportCol]
  · exact (Run.oneQ E).congr fun _ ↦ by simp [extra,signedUnit,extraSign]
  exact (Run.oneQ E).negQ.congr fun _ ↦ by simp [extra,signedUnit,extraSign]

private lemma host {A : Ω → Input} (h : SP E (fun u ↦ (A u).src)) :
    SP E (fun u ↦ graphicHostReduction_aux_construction.Compute.src (A u).hostData) := by
  let D := fun u ↦ (A u).firstSplit
  have split : SP E (fun u ↦ norm (D u)) :=
    normalize (M := fun u ↦ (A u).S.M) (P := fun u ↦ (A u).S.P)
      (L := fun u ↦ (A u).S.Λ ∘ ownerOf (A u).S (A u).good) (fun u ↦ private_tu (A u).good)
      (fun u ↦ coherent (A u).good _ (onPart _ _)) h.fst h.snd.fst h.snd.snd.fst
  refine ((h.fst.add (Run.const E 2)).both ((addM split).both
    ((addP split).both (blocks split)))).both (split.snd.fst.len.vec ?_)
  intro F f hj
  exact find (E := F) (D := fun u ↦ D u.1) (a := fun u ↦ (D u.1).b u.2)
    (split.pull f) ((split.snd.fst.pull f).get (i := Sigma.snd) hj)

section

variable {A : Ω → Input} {R : ∀ u, Result (A u)}

private lemma removed {a : ∀ u, Fin (n u)} (hv : SP E (fun u ↦ .idx (v u)))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .bit (decide (remove (v u) (a u)))) :=
  ((ha.eq hv).disj (ha.eq (hv.add (Run.one E)))).congr fun _ ↦
    congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private lemma dropList {L : ∀ u, TerminalList (n u)}
    (hv : SP E (fun u ↦ .idx (v u))) (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ (lower (v u) (L u)).input) := by
  have g := hl.snd.len.any (R := fun u j ↦ remove (v u) j ∧ ((L u).sign j).isSome)
    fun F f j ↦ (removed (E := F) (a := Sigma.snd) (hv.pull f) j).conj
      ((hl.snd.pull f).get (i := Sigma.snd) j).fst.holds
  refine (hl.fst.holds.disj g).both (hl.snd.len.vec fun F f j ↦ ?_)
  have er := removed (E := F) (a := Sigma.snd) (hv.pull f) j
  refine (er.ite ((Run.no F).both (Run.no F)) ((hl.snd.pull f).get (i := Sigma.snd) j)).congr
    fun u ↦ ?_
  by_cases he : remove (v u.1) u.2 <;> simp [lower,he]

private lemma lastSplit (ha : SP E (fun u ↦ (A u).src))
    (hr : SP E (fun u ↦ (R u).reply)) : SP E (fun u ↦ norm (R u).D) := by
  let f := fun u ↦ old (A u).n (R u).d
  let M := fun u ↦ (R u).V.M.submatrix id (f u)
  let P := fun u ↦ restrictP (A u).S.v (R u).V.P (f u)
  have first : SP E (fun u ↦ .indices fun j ↦ (f u j).val) :=
    ha.fst.vec fun _ _ j ↦ j
  have hm : SP E (fun u ↦ .mat (overQ (M u))) := hr.fst.snd.fst.pickColumns first
  have hp : SP E (fun u ↦ .mat (overQ (P u))) := by
    have mat := hr.fst.snd.snd.fst
    refine mat.len.vec fun F l i ↦ (ha.fst.pull l).vector fun G g j ↦ ?_
    have er := removed (E := F) (a := Sigma.snd) (ha.snd.snd.fst.len.pull l) i
    have x := (((mat.pull l).get (i := Sigma.snd) i).pull g).get
      (i := fun u ↦ f u.1.1 u.2) j
    refine ((er.pull g).ite (Run.zeroQ G) x).congr fun u ↦ ?_
    simp only [P,overQ,Matrix.map_apply,restrictP,Matrix.of_apply]
    split <;> rfl
  exact normalize (M := M) (P := P) (L := fun u ↦ (R u).D.L)
    (fun u ↦ (private_tu (R u).ok.1).submatrix _ _)
    (fun u ↦ keep _ (coherent (R u).ok.1 _ (onPart _ _)) _) ha.fst hm hp

private lemma ownerCode {j : ∀ u, Fin (A u).n}
    (hr : SP E (fun u ↦ (R u).reply)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ ((R u).V.Λ (ownerOf (R u).V (R u).ok.1
      (old (A u).n (R u).d (j u)))).input) := by
  let f := fun u ↦ old (A u).n (R u).d (j u)
  have v := hr.fst.snd.snd.snd
  have o := v.len.selectIndex (R := fun u i ↦ f u ∈ (R u).V.part i)
    (fun u ↦ (R u).ok.1.2.1 (f u)) fun F g i ↦
      ((v.pull g).get (i := Sigma.snd) i).fst.mem (E := F) (i := fun u ↦ f u.1) (hj.pull g)
  refine (v.get (i := fun u ↦ Machine.pick ((R u).ok.1.2.1 (f u))) o).snd.congr fun u ↦ ?_
  have eq : Machine.pick ((R u).ok.1.2.1 (f u)) = ownerOf (R u).V (R u).ok.1 (f u) := by
    by_contra ne
    exact disjoint_left.mp ((R u).ok.1.1.2.1 ne) (pick_spec ((R u).ok.1.2.1 (f u)))
      (onPart (R u).V (R u).ok.1 (f u))
  rw [eq]

private lemma label {i : ∀ u, Fin (R u).D.roots.card}
    (ha : SP E (fun u ↦ (A u).src)) (hr : SP E (fun u ↦ (R u).reply))
    (h : SP E (fun u ↦ norm (R u).D)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ ((R u).D.L ((R u).D.root (i u))).input) :=
  dropList ha.snd.snd.fst.len (ownerCode (R := R) (j := fun u ↦ (R u).D.root (i u)) hr
    (((roots h).orderedIndices fun _ ↦ rfl).get (i := i) hi))

end
open graphicHostReduction_aux_construction (Piece)
open graphicHostReduction_aux_construction.Compute (coded merge_program at_slot)

private abbrev view {n v} (U : Prepared n v) : Board n v :=
  ⟨U.W.F,U.W.r,U.localT,U.localP,U.basis⟩

private def info {n v} (U : Prepared n v) :=
  Value.pair (.mask U.W.F) (.pair (view U).data U.W.L.input)

section

variable {t : ∀ u, ∀ e, terminalCount ((D u).L e) ≤ 3}

private lemma prepare (h : SP E (fun u ↦ norm (D u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hl : SP E (fun u ↦ ((D u).L ((D u).root (i u))).input)) :
    SP E (fun u ↦ info ((D u).prepared (t u) (i u))) := by
  refine (blockMask (i := i) h hi).both (((localData (i := i) h hi).congr ?_).both hl)
  intro u
  have e : ((D u).prepared (t u) (i u)).localP = (D u).localP (i u) :=
    (D u).piece_eq _ _
  change (board (D u) (i u)).data = (view ((D u).prepared (t u) (i u))).data
  simp only [Board.data,view,e]
  rfl

private lemma pieceCode (h : SP E (fun u ↦ norm (D u))) (hi : SP E (fun u ↦ .idx (i u).val))
    (hL : SP E (fun u ↦ info ((D u).prepared (t u) (i u)))) :
    SP E (fun u ↦ coded ((D u).prepared (t u) (i u)).piece) := by
  have rows := (rowMask (i := i) h hi).orderedIndices fun _ ↦ rfl
  let U := fun u ↦ (D u).prepared (t u) (i u)
  have trimmed := Board.trimCode (B := fun u ↦ view (U u)) (L := fun u ↦ (U u).W.L)
    hL.snd.fst hL.snd.snd
  refine (h.snd.snd.fst.pickRows rows).both
    ((h.snd.snd.snd.len.vec ?_).both (hL.fst.both trimmed))
  intro F f j
  refine (h.fst.pull f).vector fun G g k ↦ ?_
  have a := ((hL.fst.pull (g.trans f)).get (i := Sigma.snd) k)
  have b := (((h.snd.snd.snd.pull f).get (i := Sigma.snd) j).pull g).get (i := Sigma.snd) k
  refine (a.ite b (Run.zeroQ G)).congr fun u ↦ ?_
  by_cases he : u.2 ∈ (D u.1.1).F (i u.1.1) <;>
    simp [Prepared.piece,Split.prepared,Split.piece,he]

private lemma systemCode (h : SP E (fun u ↦ norm (D u)))
    (infos : SP E (fun u ↦ .vec (D u).roots.card fun j ↦ info ((D u).prepared (t u) j))) :
    SP E (fun u ↦ (Prepared.out ((D u).prepared (t u))).input) := by
  refine (merge_program (W := fun u j ↦ ((D u).prepared (t u) j).piece) h.fst
    h.snd.snd.snd.len (infos.len.vec ?_)).fst
  intro F f j
  exact pieceCode (E := F) (D := fun u ↦ D u.1) (i := Sigma.snd) (t := fun u ↦ t u.1)
    (h.pull f) j ((infos.pull f).get (i := Sigma.snd) j)

end

private lemma cons {x : ∀ u, Fin (n u+1) → Value}
    (ha : SP E (fun u ↦ x u 0)) (hs : SP E (fun u ↦ .vec (n u) fun j ↦ x u j.succ)) :
    SP E (fun u ↦ .vec (n u+1) (x u)) := by
  refine (hs.len.add (Run.one E)).vec fun F f hi ↦ ?_
  refine (hi.eq (Run.zero F)).branchOn ?_ ?_
  · intro G g
    refine (ha.pull (g.trans f)).congr fun i ↦ congrArg (x i.1.1) (Fin.ext i.2.symm)
  intro G g
  let j := fun i : {i : Steps fun u ↦ n u + 1 // ¬ i.2.val = 0} ↦
    (⟨i.1.2.val-1,by have hi : i.1.2.val < n i.1.1+1 := i.1.2.isLt; omega⟩ : Fin (n i.1.1))
  refine ((hs.pull (g.trans f)).get (i := j) ((hi.pull g).sub (Run.one G))).congr fun i ↦ ?_
  exact congrArg (x i.1.1) (Fin.ext (by simp [j]; have := i.2; omega))

variable {U : ∀ u, Prepared (n u) (v u)}

private abbrev rank {n v} (U : Prepared n v) := U.B.r

private abbrev used {n v} (U : Prepared n v) := slots U.localP U.W.L

private lemma slotMask (h : SP E (fun u ↦ info (U u))) :
    SP E (fun u ↦ .mask (used (U u))) := by
  refine cons (n := v) ?_ (h.snd.snd.snd.len.vec ?_)
  · exact (Board.ground (B := fun u ↦ view (U u)) (L := fun u ↦ (U u).W.L)
      h.snd.fst h.snd.snd).iff fun _ ↦ by simp [used,slots,view]
  intro F f ha
  refine (Board.activeCode (E := F) (B := fun u ↦ view (U u.1)) (a := Sigma.snd)
    (h.snd.fst.pull f) (fun u ↦ (U u.1).W.L) ha).iff fun _ ↦ ?_
  simp [used,slots,view]

private lemma rankCode (h : SP E (fun u ↦ info (U u))) :
    SP E (fun u ↦ .idx (rank (U u))) := (slotMask h).card.sub (Run.one E)

private abbrev order {n v} (U : Prepared n v) (j : Fin (rank U+1)) :=
  (finSuccEquiv v).symm (idx U.localP U.W.L j)

private lemma orderCode {j : ∀ u, Fin (rank (U u)+1)} (h : SP E (fun u ↦ info (U u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (order (U u) (j u)).val) := by
  have mask := slotMask h
  refine ((Run.zero E).lt mask.card).branchOn ?_ ?_
  · intro F f
    have sz (u : {u // 0 < (used (U u)).card}) : (used (U u.1)).card = rank (U u.1)+1 := by
      change _ = (used (U u.1)).card - 1 + 1
      have := u.2
      omega
    refine (((mask.pull f).orderedIndices sz).get (i := fun u ↦ j u.1) (hj.pull f)).congr
      fun u ↦ ?_
    have e : 0 < (slots (U u.1).localP (U u.1).W.L).card := u.2
    simp only [order,idx,dite_eq_left e,Equiv.symm_apply_apply]
    rfl
  intro F f
  refine (Run.zero F).congr fun u ↦ ?_
  have e : ¬0 < (slots (U u.1).localP (U u.1).W.L).card := u.2
  simp [order,idx,e]

section

variable {j : ∀ u, Fin (rank (U u)+1)}
    {e : ∀ u, Fin (U u).W.F.card}

private lemma pointCode (h : SP E (fun u ↦ info (U u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .integerVector ((U u).B.a (j u))) := by
  have o := orderCode (j := j) h hj
  refine h.snd.snd.snd.len.vector fun F f hx ↦ ?_
  have a := epsInt (E := F) (L := fun u ↦ (U u.1).W.L) (a := Sigma.snd) (h.snd.snd.pull f) hx
  refine (((o.pull f).eq (hx.add (Run.one F))).iteQ a (Run.zeroQ F)).congr fun u ↦ ?_
  let d := U u.1
  let i := idx d.localP d.W.L (j u.1)
  change Value.rat (if ((finSuccEquiv _).symm i).val = u.2.val+1 then _ else _) =
    Value.rat (node d.W.L i u.2 : ℚ)
  have eq : ((finSuccEquiv _).symm i).val = u.2.val+1 ↔ i = some u.2 := by
    change ((finSuccEquiv _).symm i).val = u.2.succ.val ↔ _
    rw [Fin.val_inj,Equiv.symm_apply_eq,finSuccEquiv_succ]
  rw [point_coord]
  by_cases a : i = some u.2
  · rw [ite_eq_left a,ite_eq_left (eq.mpr a)]
  rw [ite_eq_right a,ite_eq_right (mt eq.mp a),Int.cast_zero]

private lemma coordCode (h : SP E (fun u ↦ info (U u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) (he : SP E (fun u ↦ .idx (e u).val)) :
    SP E (fun u ↦ .rat (coord (U u).W.L (idx (U u).localP (U u).W.L (j u))
      ((U u).localP.col ((view (U u)).e (e u))) : ℚ)) := by
  let x := fun u ↦ (U u).localP.col ((view (U u)).e (e u))
  have vec := Board.col (B := fun u ↦ view (U u)) (i := e) h.snd.fst he
  have neg := threeTerminalsAndTheMinorSet_aux_code.sum (L := fun u ↦ (U u).W.L)
    (x := x) h.snd.snd vec
  have p := orderCode (j := j) h hj
  have selected := h.snd.snd.snd.len.sumQ (x := fun u l ↦
      if (order (U u) (j u)).val = l.val+1 then ((ε (U u).W.L l : ℤ) : ℚ) * x u l else 0)
    (fun F f l ↦ ((p.pull f).eq (l.add (Run.one F))).iteQ
      ((epsInt (E := F) (L := fun u ↦ (U u.1).W.L) (a := Sigma.snd) (h.snd.snd.pull f) l).mulQ
        ((vec.pull f).get (i := Sigma.snd) l)) (Run.zeroQ F))
  refine ((p.eq (Run.zero E)).iteQ neg selected).congr fun u ↦ ?_
  unfold order
  cases hidx : idx (U u).localP (U u).W.L (j u) with
  | none => simp [coord,missing,x]
  | some a =>
    simp [coord,Fin.val_inj,x]

private lemma matrixA (h : SP E (fun u ↦ info (U u))) :
    SP E (fun u ↦ .integerMatrix ((U u).B.A.submatrix id (view (U u)).e)) := by
  have r := rankCode h
  refine r.vec fun F f i ↦ (h.fst.card.pull f).vector fun G g he ↦ ?_
  let Z := Steps fun u : Steps (fun u ↦ rank (U u)) ↦ (U u.1).W.F.card
  let t := fun (u : Z) (j : Fin (rank (U u.1.1)+1)) ↦
    coord (U u.1.1).W.L (idx (U u.1.1).localP (U u.1.1).W.L j)
      ((U u.1.1).localP.col ((view (U u.1.1)).e u.2))
  refine (((r.add (Run.one E)).pull (g.trans f)).sumQ
    (x := fun (u : Z) j ↦ if j.val ≤ u.1.2.val then (t u j : ℚ) else 0) ?_).congr fun u ↦ ?_
  · intro J q j
    have c := coordCode (E := J) (U := fun u ↦ U u.1.1.1) (j := Sigma.snd)
      (e := fun u ↦ u.1.2) (h.pull (q.trans (g.trans f))) j (he.pull q)
    exact (j.le (i.pull (q.trans g))).iteQ c (Run.zeroQ J)
  change _ = Value.rat (↑(∑ j, if j.val ≤ u.1.2.val then t u j else 0))
  simp [apply_ite Int.cast]

end
open threeTerminalsAndTheMinorSet_aux_charts
open terminalDifferencesInConnectedBlocks_aux_basis (fund)
open Approx (portCount)

private lemma portSize (h : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .idx (portCount (n u))) :=
  (h.eq (Run.const E 2)).iteIdx (Run.const E 3) h

section

variable {n v : ℕ} (U : Prepared n v)

private def rowPart (j : Fin U.W.r ⊕ Fin (rank U)) :=
  Value.pair (blockVector fun e ↦ rows U.B j (.inl e))
    (.integerVector fun k ↦ rows U.B j (.inr k))

private lemma row_eq :
    Value.vec (U.W.r + rank U) (Fin.append (rowPart U ∘ Sum.inl) (rowPart U ∘ Sum.inr)) =
      (rowBasis U.B).output := by
  refine Value.vec_eq (by simp [rowBasis,packed,rank]; rfl) ?_
  intro i j e
  let c := finCongr (show U.W.r + rank U = Fintype.card (Fin U.B.p ⊕ Fin U.B.r)
    by simp [rank]; rfl)
  have eq : c.symm j = i := Fin.ext e.symm
  change _ = rowPart U (finSumFinEquiv.symm (c.symm j))
  rw [eq]
  induction i using Fin.addCases <;> simp

end

private lemma rowProgram (h : SP E (fun u ↦ info (U u)))
    (mat : SP E (fun u ↦ .integerMatrix ((U u).B.A.submatrix id (view (U u)).e))) :
    SP E (fun u ↦ (rowBasis (U u).B).output) := by
  have count := portSize (rankCode h)
  have l : SP E (fun u ↦ .vec (U u).W.r (rowPart (U u) ∘ Sum.inl)) := by
    refine h.snd.fst.snd.fst.len.vec fun F f hi ↦ ?_
    refine ((h.snd.fst.snd.snd.fst.pull f).get (i := Sigma.snd) hi).both
      ((count.pull f).vector ?_)
    intro G g j
    exact (Run.zeroQ G).congr fun _ ↦ by change Value.rat 0 = Value.rat ((0 : ℤ) : ℚ); simp
  have r : SP E (fun u ↦ .vec (rank (U u)) (rowPart (U u) ∘ Sum.inr)) := by
    refine (rankCode h).vec fun F f hi ↦ ?_
    refine ((mat.pull f).get (i := Sigma.snd) hi).both ((count.pull f).vector ?_)
    intro G g j
    have val := (j.eq (hi.pull g)).iteQ (Run.oneQ G) (Run.zeroQ G)
    refine ((j.lt ((rankCode h).pull (g.trans f))).iteQ val (Run.oneQ G).negQ).congr fun u ↦ ?_
    change _ = Value.rat (cyclic _ u.1.2 u.2 : ℚ)
    simp [cyclic,apply_ite Int.cast,rank]
  exact (l.appendArray r).congr fun u ↦ row_eq (U u)

private def indices {n v} (U : Prepared n v) :=
  univ.filter fun j ↦ (view U).e j ∉ Set.range U.basis

private lemma indicesCode (h : SP E (fun u ↦ info (U u))) :
    SP E (fun u ↦ .mask (indices (U u))) := by
  refine h.fst.card.mask fun F f hi ↦ ?_
  exact (Board.free (E := F) (B := fun u ↦ view (U u.1)) (i := Sigma.snd)
    (h.snd.fst.pull f) hi).iff fun _ ↦ by simp [indices,view]

section

variable {n v : ℕ} (U : Prepared n v)

private lemma free_iff {E : Type} [Fintype E] (B : BlockChart v E) (i : E) :
    i ∈ free B ↔ i ∉ Set.range B.basis := by simp [free]

private def freeIso : ↥(indices U) ≃o ↥(free U.B) where
  toFun j := ⟨(view U).e j,(free_iff U.B _).mpr (mem_filter.mp j.property).2⟩
  invFun j := ⟨(view U).e.symm j,mem_filter.mpr ⟨mem_univ _,by
    rw [OrderIso.apply_symm_apply]; exact not_basic U.B j⟩⟩
  left_inv _ := Subtype.ext (OrderIso.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (OrderIso.apply_symm_apply _ _)
  map_rel_iff' := by intro a b; exact (view U).e.le_iff_le

private def kPart (j : Fin U.W.F.card) :=
  let e := (view U).e j
  Value.pair (blockVector (fund U.B.T U.B.basis e)) (.integerVector ((Δ U.B.A).col e))

private lemma k_eq :
    Value.vec (indices U).card (fun i ↦ kPart U ((indices U).orderEmbOfFin rfl i)) =
      (kernelBasis U.B).output := by
  have h : (indices U).card = Fintype.card ↥(free U.B) :=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr (freeIso U).toEquiv)
  refine Value.vec_eq h fun i j he ↦ ?_
  let a := ((indices U).orderIsoOfFin rfl).trans (freeIso U)
  let b := (free U.B).orderIsoOfFin (show (free U.B).card = Fintype.card ↥(free U.B) by simp)
  have eq : a i = b j := by
    have iso : a = (Fin.castOrderIso h).trans b := Subsingleton.elim _ _
    rw [iso]
    exact congrArg b (Fin.ext he)
  let g := fun l : ↥(free U.B) ↦ Value.pair (blockVector (fund U.B.T U.B.basis l.val))
    (.integerVector ((Δ U.B.A).col l.val))
  exact congrArg g eq

end

private lemma fundProgram {i : ∀ u, Fin (U u).W.F.card} (h : SP E (fun u ↦ info (U u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ blockVector (fund (U u).B.T (U u).B.basis ((view (U u)).e (i u)))) := by
  let F := fun u ↦ view (U u)
  have a := h.snd.fst.snd.fst
  have b := h.snd.fst.snd.snd.fst
  refine h.fst.card.vector fun G g hj ↦ ?_
  let Z := Steps (fun u ↦ (U u).W.F.card)
  have cor := (a.len.pull g).sumQ (x := fun (u : Z) r ↦
      if (F u.1).e u.2 = (F u.1).b r then
        ((F u.1).T r ((F u.1).e (i u.1)) : ℚ) else 0) (fun J f hr ↦ by
    have eq := (hj.pull f).eq ((a.pull (f.trans g)).get (i := Sigma.snd) hr)
    have val := ((b.pull (f.trans g)).get (i := Sigma.snd) hr).get
      (i := fun u ↦ i u.1.1) (hi.pull (f.trans g))
    refine (eq.ite val (Run.zeroQ J)).congr fun u ↦ ?_
    simp only [F,Fin.val_inj,OrderIso.eq_symm_apply]
    split <;> rfl)
  refine (((hj.eq (hi.pull g)).iteQ (Run.oneQ G) (Run.zeroQ G)).subQ cor).congr fun u ↦ ?_
  change _ = Value.rat ((fund (F u.1).T (F u.1).b ((F u.1).e (i u.1)) ((F u.1).e u.2) : ℤ) : ℚ)
  simp [fund,Fin.val_inj,apply_ite Int.cast]

private lemma deltaProgram {i : ∀ u, Fin (U u).W.F.card}
    (mat : SP E (fun u ↦ .integerMatrix ((U u).B.A.submatrix id (view (U u)).e)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .integerVector ((Δ (U u).B.A).col ((view (U u)).e (i u)))) := by
  let x := fun u ↦ (U u).B.A.col ((view (U u)).e (i u))
  have val : SP E (fun u ↦ .integerVector (x u)) :=
    mat.len.vector fun _ g hj ↦ ((mat.pull g).get (i := Sigma.snd) hj).get
      (i := fun u ↦ i u.1) (hi.pull g)
  have l : SP E (fun u ↦ .integerVector (Fin.snoc (x u) (0 : ℤ))) := by
    refine (val.appendArray (b := fun _ (_ : Fin 1) ↦ .rat 0)
      ((Run.one E).vec fun F _ _ ↦ Run.zeroQ F)).congr fun u ↦ congrArg (Value.vec _) ?_
    funext j
    induction j using Fin.lastCases with
    | last =>
      rw [show Fin.last (U u).B.r = Fin.natAdd (U u).B.r (0 : Fin 1) from Fin.ext (by simp)]
      rw [Fin.append_right]
      simp [show Fin.natAdd (U u).B.r (0 : Fin 1) = Fin.last (U u).B.r from Fin.ext (by simp)]
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact Fin.append_left _ _ _
  have r : SP E (fun u ↦ .integerVector (Fin.cons (0 : ℤ) (x u))) := by
    refine cons (n := fun u ↦ rank (U u)) ?_ ?_
    · exact (Run.zeroQ E).congr fun _ ↦ by simp
    refine val.congr fun u ↦ congrArg (Value.vec _) ?_
    funext; simp
  refine l.len.vector fun F f hj ↦ ?_
  exact (((l.pull f).get (i := Sigma.snd) hj).subQ
    ((r.pull f).get (i := Sigma.snd) hj)).congr fun _ ↦ by simp [Δ,x,Matrix.col]

private lemma kernelProgram (h : SP E (fun u ↦ info (U u)))
    (mat : SP E (fun u ↦ .integerMatrix ((U u).B.A.submatrix id (view (U u)).e))) :
    SP E (fun u ↦ (kernelBasis (U u).B).output) := by
  have idx := (indicesCode h).orderedIndices fun _ ↦ rfl
  refine (idx.len.vec (x := fun u j ↦ kPart (U u) ((indices (U u)).orderEmbOfFin rfl j))
    ?_).congr fun u ↦ k_eq (U u)
  intro F f hj
  have hi := (idx.pull f).get (i := Sigma.snd) hj
  let a := fun u : Steps (fun u ↦ (indices (U u)).card) ↦ (indices (U u.1)).orderEmbOfFin rfl u.2
  exact (fundProgram (E := F) (U := fun u ↦ U u.1) (i := a) (h.pull f) hi).both
    (deltaProgram (E := F) (U := fun u ↦ U u.1) (i := a) (mat.pull f) hi)

section

variable {k : Ω → ℕ} {W : ∀ u, Fin (k u) → Prepared (n u) (v u)}

private lemma descriptions
    (data : SP E (fun u ↦ .vec (k u) fun j ↦ info (W u j))) :
    SP E (fun u ↦ .vec (k u) fun j ↦ (Prepared.desc (W u) j).output) := by
  let r := fun u j ↦ (W u j).W.r
  have sizes : SP E (fun u ↦ .vec (k u) fun j ↦ .idx (r u j)) :=
    data.len.vec fun F f hi ↦ ((data.pull f).get (i := Sigma.snd) hi).snd.fst.snd.fst.len
  refine data.len.vec fun F f hi ↦ ?_
  let V := fun u : Steps k ↦ W u.1 u.2
  have h : SP F (fun u ↦ info (V u)) := (data.pull f).get (i := Sigma.snd) hi
  have mat := matrixA (U := V) h
  have terms : SP F (fun u ↦ .vec (rank (V u)+1) fun i ↦ .integerVector ((V u).B.a i)) :=
    ((rankCode h).add (Run.one F)).vec fun G g j ↦
      pointCode (E := G) (U := fun u ↦ V u.1) (j := Sigma.snd) (h.pull g) j
  refine (h.snd.fst.snd.fst.len.vec ?_).both
    (terms.both (mat.both ((kernelProgram h mat).both (rowProgram h mat))))
  intro G g hj
  have a := at_slot (E := G) (t := fun u ↦ k u.1.1) (r := fun u ↦ r u.1.1)
    (i := fun u ↦ u.1.2) (j := Sigma.snd) (sizes.pull (g.trans f)) (hi.pull g) hj
  have b := (h.snd.fst.snd.fst.pull g).get (i := Sigma.snd) hj
  have c := ((h.fst.orderedIndices (fun _ ↦ rfl)).pull g).get
    (i := fun u ↦ (view (V u.1)).e.symm ((V u.1).basis u.2)) b
  refine a.both (c.congr fun u ↦ ?_)
  have eq := (view (V u.1)).e.apply_symm_apply ((V u.1).basis u.2)
  exact congrArg (fun x ↦ Value.idx (Subtype.val x).val) eq

end

private lemma answer {A : Ω → Input} {R : ∀ u, Result (A u)}
    (ha : SP E (fun u ↦ (A u).src)) (hr : SP E (fun u ↦ (R u).reply)) :
    SP E (fun u ↦ (R u).answer) := by
  have h := lastSplit (R := R) ha hr
  have prepared : SP E (fun u ↦ .vec (R u).D.roots.card fun j ↦ info ((R u).parts j)) := by
    refine (roots h).card.vec fun F f j ↦ ?_
    have l := label (E := F) (A := fun u ↦ A u.1) (R := fun u ↦ R u.1) (i := Sigma.snd)
      (ha.pull f) (hr.pull f) (h.pull f) j
    exact prepare (E := F) (D := fun u ↦ (R u.1).D) (i := Sigma.snd)
      (t := fun u ↦ small (n := (A u.1).n) (d := (R u.1).d) (A u.1).S.v
        (R u.1).V (R u.1).ok.1 (R u.1).ok.2.2.1) (h.pull f) j l
  exact (systemCode (D := fun u ↦ (R u).D)
    (t := fun u ↦ small (n := (A u).n) (d := (R u).d) (A u).S.v
      (R u).V (R u).ok.1 (R u).ok.2.2.1) h prepared).both
    (descriptions (W := fun u ↦ (R u).parts) prepared)

open graphicHostReduction_aux_construction.Compute (src budget)

def size (A : Input) := A.size + (start A.src).width

lemma words : Time size (fun A ↦ A.src.words) := by
  have hn : Time size (fun A ↦ A.n) := Small.base.mono fun A ↦ by unfold size Input.size; omega
  have hm : Time size (fun A ↦ A.S.m) := Small.base.mono fun A ↦ by unfold size Input.size; omega
  have hv : Time size (fun A ↦ A.S.v) := Small.base.mono fun A ↦ by unfold size Input.size; omega
  have ht : Time size (fun A ↦ A.S.t) := Small.base.mono fun A ↦ by unfold size Input.size; omega
  refine WordCost.pair (hn.add (.const 1)) (WordCost.pair ?_ (WordCost.pair ?_
    (WordCost.vec ht (WordCost.vec (hn.pull Sigma.fst) (.const 1)))))
  · exact WordCost.vec hm (WordCost.vec (hn.pull Sigma.fst) (.const 1))
  exact WordCost.vec hv (WordCost.vec (hn.pull Sigma.fst) (.const 1))

private def baseEnv : Env Input where
  oracle _ := silent
  N := size
  src := Input.src
  pre _ _ := True
  words := words
  width := Small.base.mono fun _ ↦ le_trans (le_max_right _ _) (Nat.le_add_left _ _)

open graphicHostReduction_aux_construction (Work Piece family verified)

def actual {A : Input} (P : ∀ i, Work A.hostData i) : Result A :=
  ⟨_,(family P).output,Piece.owner (family P).all,(verified P).1,(verified P).2⟩

/-- Compose the host program with normalization on the original columns.
Only the host reduction uses the bit-time allowance. -/
private lemma reduce :
    ∃ P : ∀ (A : Input) i, Work A.hostData i,
      finalHost_aux_runs baseEnv (fun A ↦ start A.src) (fun A ↦ (actual (A := A) (P A)).reply) := by
  have input : SP baseEnv (fun A ↦ src A.hostData) := host (A := id) (Run.arg baseEnv)
  have pre : finalHost_aux_runs baseEnv (fun A ↦ start A.src) (fun A ↦ start (src A.hostData)) :=
    finalHost_aux_seed (fun _ ↦ rfl)
      (((Run.one baseEnv).both (Run.oneQ baseEnv)).both input)
  have hw : Time size (fun A ↦ (start (src A.hostData)).width) := (finalHost_aux_out pre).2
  have hv : Time size (fun A ↦ budget A.hostData) :=
    ((input.fst.fst.idx_time.add input.fst.snd.fst.len.idx_time).add
      input.fst.snd.snd.fst.len.idx_time).add input.fst.snd.snd.snd.len.idx_time
  have bill := ((hv.add hw).add (.const 2))
  -- Use the implementation of Lemma 11.2, retaining its family of pieces.
  obtain ⟨p,d,e,run⟩ := graphicHostReduction_aux_construction.Compute.finish
    graphicHostReduction_aux_construction.Compute.pack
  have step (A : Input) : ∃ (t : Cost) (P : ∀ i, Work A.hostData i),
      p.Exec (start (src A.hostData)) t (actual (A := A) P).reply ∧ t.calls = 0 ∧
      t.time ≤ (budget A.hostData + (start (src A.hostData)).width + 2)^d ∧
      t.bits ≤ (budget A.hostData + (start (src A.hostData)).width + 2)^e := by
    obtain ⟨t,_,exe,free,tm,bt,P,rfl⟩ := run A.hostData
    exact ⟨t,P,exe,free,tm,bt⟩
  choose t P h using step
  exact ⟨P,finalHost_aux_comp pre ⟨p,t,fun A ↦ (h A).1,fun A ↦ (h A).2.1,
    (bill.pow d).mono fun A ↦ (h A).2.2.1,(bill.pow e).mono fun A ↦ (h A).2.2.2⟩⟩

lemma program :
    ∃ (q : Program) (d e : ℕ), ∀ A : Input, BitRun q d e A.size A.src fun out ↦
      ∃ P : ∀ i, Work A.hostData i, out = (actual (A := A) P).answer := by
  obtain ⟨P,hr⟩ := reduce
  let R := fun A ↦ actual (A := A) (P A)
  have seed := (Run.one baseEnv).both (Run.oneQ baseEnv)
  have data := finalHost_aux_both
    (finalHost_aux_seed (E := baseEnv) (fun _ ↦ rfl) (Run.arg baseEnv)) hr
  obtain ⟨time,width⟩ := finalHost_aux_out data
  let D : Env Input := ⟨fun _ ↦ silent,size,fun A ↦ .pair A.src (R A).reply,fun _ _ ↦ True,
    time,width⟩
  have before : finalHost_aux_runs baseEnv (fun A ↦ start A.src) (fun A ↦ start (D.src A)) :=
    finalHost_aux_both (finalHost_aux_seed (fun _ ↦ rfl) seed) data
  have after : finalHost_aux_runs baseEnv (fun A ↦ start (D.src A)) (fun A ↦ (R A).answer) :=
    finalHost_aux_seed (E := D) (fun _ ↦ rfl)
      (answer (A := id) (R := R) (Run.arg D).fst (Run.arg D).snd)
  obtain ⟨q,t,exe,free,⟨d,tm⟩,e,bt⟩ := finalHost_aux_comp before after
  exact ⟨q,d,e,fun A ↦ ⟨t A,_,exe A,free A,tm A 0 trivial,bt A 0 trivial,P A,rfl⟩⟩

end threeTerminalsAndTheMinorSet_aux_code

namespace threeTerminalsAndTheMinorSet_aux_product

open Shared Module
open private block_rows from GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap
open private factor_det from GroupOptimization.DeltaModularIP.Shared.Cap.Duality

variable {E F : Type} [Fintype E] [Fintype F] {p q : ℕ}

def Powers (U : RationalSpace E) (a : ℕ) :=
  spectrum U = {d | ∃ j ≤ a, d = 2 ^ j}

private lemma primitive {U : RationalSpace E} {A : Matrix (Fin p) E ℤ}
    (h : Cap.Presents A U) (prim : Cap.content A = 1) (d : ℕ) :
    d ∈ spectrum U ↔ d ≠ 0 ∧ ∃ I, Cap.magnitude A I = d := by
  rw [spectrum_eq,h.spectrum_eq]
  simp [Cap.matrixSpectrum,Cap.normalized,prim]

omit [Fintype E] [Fintype F] in
private lemma combine (A : Matrix (Fin p) E ℤ) (B : Matrix (Fin q) F ℤ)
    (I : Fin p → E) (J : Fin q → F) :
    ∃ k, Cap.magnitude (Cap.DisjointCap.block A B) k =
      Cap.magnitude A I * Cap.magnitude B J := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let k := Sum.map I J ∘ e.symm
  refine ⟨k,?_⟩
  have eq : (((Cap.DisjointCap.block A B).submatrix id k).submatrix e e) =
      fromBlocks (A.submatrix id I) 0 0 (B.submatrix id J) := by
    ext (i|i) (j|j) <;> simp [Cap.DisjointCap.block,k,e]
  rw [Cap.magnitude,← det_submatrix_equiv_self e,eq,det_fromBlocks_zero₂₁,Int.natAbs_mul]
  rfl

/-- Primitive block presentations make the content of the direct sum one.
Its nonzero maximal minors are precisely the pairwise products. -/
private lemma sum {U : RationalSpace E} {V : RationalSpace F}
    (hu : Powers U p) (hv : Powers V q) : Powers (Binary.directSum U V) (p+q) := by
  unfold Powers at hu hv
  let r := finrank ℚ U
  let s := finrank ℚ V
  obtain ⟨A,hA,pa⟩ := Cap.exists_primitive_presentation U
  obtain ⟨B,hB,pb⟩ := Cap.exists_primitive_presentation V
  let M := Cap.DisjointCap.block A B
  have rows : Cap.rowSpace M = Binary.directSum U V := by
    unfold M; rw [block_rows,hA.2,hB.2]
  have pres : Cap.Presents M (Binary.directSum U V) := by
    refine ⟨?_,rows⟩
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_fin]
    change _ = finrank ℚ (Cap.rowSpace M)
    rw [rows,Binary.finrank_directSum]
  have get (a b : ℕ) (ha : a ≤ p) (hb : b ≤ q) :
      ∃ I, Cap.magnitude M I = 2 ^ (a+b) := by
    obtain ⟨I,hi⟩ := ((primitive hA pa _).mp (hu.symm ▸
      (show (2:ℕ)^a ∈ {d | ∃ j ≤ p, d = 2 ^ j} from ⟨_,ha,rfl⟩))).2
    obtain ⟨J,hj⟩ := ((primitive hB pb _).mp (hv.symm ▸
      (show (2:ℕ)^b ∈ {d | ∃ j ≤ q, d = 2 ^ j} from ⟨_,hb,rfl⟩))).2
    simpa only [hi,hj,pow_add] using combine A B I J
  have pm : Cap.content M = 1 := by
    obtain ⟨I,eq⟩ := get 0 0 (Nat.zero_le _) (Nat.zero_le _)
    exact Nat.eq_one_of_dvd_one (by simpa [eq] using Cap.content_dvd M I)
  unfold Powers
  ext d
  rw [primitive pres pm]
  constructor
  · rintro ⟨nz,k,rfl⟩
    let g := k ∘ (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r+s))
    have eq : ((M.submatrix id k).submatrix finSumFinEquiv finSumFinEquiv) =
        (fromBlocks A 0 0 B).submatrix id g := by
      ext i j
      simp [M,Cap.DisjointCap.block,g]
    have raw : Cap.magnitude M k = ((fromBlocks A 0 0 B).submatrix id g).det.natAbs := by
      rw [Cap.magnitude,← det_submatrix_equiv_self finSumFinEquiv,eq]
    rw [raw] at nz ⊢
    obtain ⟨I,J,e⟩ := factor_det A B g (Int.natAbs_ne_zero.mp nz)
    rw [e] at nz ⊢
    have h1 := (primitive hA pa _).mpr ⟨left_ne_zero_of_mul nz,I,rfl⟩
    have h2 := (primitive hB pb _).mpr ⟨right_ne_zero_of_mul nz,J,rfl⟩
    rw [hu] at h1
    rw [hv] at h2
    obtain ⟨a,ha,ea⟩ := h1
    obtain ⟨b,hb,eb⟩ := h2
    exact ⟨a+b,Nat.add_le_add ha hb,by rw [ea,eb,pow_add]⟩
  rintro ⟨j,le,rfl⟩
  refine ⟨by positivity,?_⟩
  simpa only [show min j p + (j-p) = j by omega] using
    get (min j p) (j-p) (min_le_right _ _) (by omega)

private def Closed (U : RationalSpace E) (X : Set E) : Prop :=
  ∀ x ∈ U, (fun e ↦ if e ∈ X then x e else 0) ∈ U

omit [Fintype E] in
private lemma closed_rows {I : Type} (M : Matrix I E ℤ) (X : Set E)
    (supports : ∀ i, (∀ e ∈ X, M i e = 0) ∨ ∀ e ∉ X, M i e = 0) : Closed (row M) X := by
  intro x hx
  change x ∈ Submodule.span ℚ (Set.range (overQ M).row) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rcases supports i with inside|outside
    · convert (row M).zero_mem using 1
      ext e
      by_cases he : e ∈ X <;> simp [he,Matrix.row,overQ,inside]
    convert (show (overQ M).row i ∈ row M from Submodule.subset_span ⟨i,rfl⟩) using 1
    ext e
    by_cases he : e ∈ X
    · simp [he]
    simp [he,Matrix.row,overQ,outside e he]
  | zero => simp only [Pi.zero_apply,ite_self]; exact (row M).zero_mem
  | add x y _ _ a b =>
    convert (row M).add_mem a b using 1
    ext e
    by_cases he : e ∈ X <;> simp [he]
  | smul a x _ h =>
    convert (row M).smul_mem a h using 1
    ext e
    by_cases he : e ∈ X <;> simp [he]

omit [Fintype E] in
private lemma join {U : RationalSpace E} {X Y : Set E}
    [Fintype X] [Fintype Y] [Fintype ↥(X ∪ Y)] (hx : Closed U X)
    (disj : Disjoint X Y) (a : Powers (proj U X) p) (b : Powers (proj U Y) q) :
    Powers (proj U (X ∪ Y)) (p+q) := by
  let f : X ⊕ Y → ↥(X ∪ Y) := Sum.elim (fun j ↦ ⟨j,Or.inl j.property⟩)
    (fun j ↦ ⟨j,Or.inr j.property⟩)
  have surj : Function.Surjective f := by
    rintro ⟨j,hj⟩
    rcases hj with h|h
    · exact ⟨.inl ⟨j,h⟩,rfl⟩
    exact ⟨.inr ⟨j,h⟩,rfl⟩
  have eq : Replication.copies (proj U (X ∪ Y)) f =
      Binary.directSum (proj U X) (proj U Y) := by
    ext x
    rw [Binary.mem_directSum]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,⟨y,hy,rfl⟩⟩
    rintro ⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
    let w := fun e ↦ if e ∈ X then (y-z) e else 0
    have hw : w ∈ U := hx _ (U.sub_mem hy hz)
    refine ⟨_,⟨_,U.add_mem hw hz,rfl⟩,?_⟩
    funext j
    cases j with
    | inl i =>
      change w i.val + z i.val = _
      simpa [w,i.property,read] using congrFun ey i
    | inr i =>
      change w i.val + z i.val = _
      have he := Set.disjoint_right.mp disj i.property
      simpa [w,he,read] using congrFun ez i
  unfold Powers
  rw [spectrum_eq,← Replication.spectrum_copies surj,eq,← spectrum_eq]
  exact sum a b

private lemma all {U : RationalSpace E} (h : Powers (proj U Set.univ) p) : Powers U p := by
  have s : Function.Surjective (Subtype.val : ↥(Set.univ : Set E) → E) :=
    fun e ↦ ⟨⟨e,trivial⟩,rfl⟩
  unfold Powers
  rw [spectrum_eq,← Replication.spectrum_copies s]
  exact h

private lemma unit {M : Matrix (Fin p) E ℤ} (tu : TU M) : Powers (row M) 0 := by
  have h : ∀ d ∈ spectrum (row M), d = 1 := by
    intro d hd
    exact le_antisymm (Cap.atMost_iff_spectrum.mp (Binary.tu_lift tu).1 d hd)
      (Cap.pos_of_mem_spectrum hd)
  obtain ⟨a,ha⟩ := Cap.spectrum_nonempty (row M)
  unfold Powers
  ext d
  simp only [Set.mem_ofPred_eq,Nat.le_zero,exists_eq_left,pow_zero]
  exact ⟨h d,fun e ↦ (e.trans (h _ ha).symm).symm ▸ ha⟩

omit [Fintype E] [Fintype F] in
private lemma map_row {I : Type} (M : Matrix I E ℤ) (f : F → E) :
    (row M).map (read ℚ f) = row (M.submatrix id f) := by
  rw [row,Submodule.map_span,← Set.range_comp]
  rfl

private lemma restrict_spec {I : Type} (M : Matrix I E ℤ) {X : Set E} (f : F → E)
    (hf : Set.range f = X) :
    spectrum (proj (row M) X) = spectrum (row (M.submatrix id f)) := by
  let g : F → X := fun j ↦ ⟨f j,hf ▸ Set.mem_range_self j⟩
  have onto : Function.Surjective g := by
    rintro ⟨e,he⟩
    obtain ⟨j,hj⟩ := (show e ∈ Set.range f from hf.symm ▸ he)
    exact ⟨j,Subtype.ext hj⟩
  rw [spectrum_eq,← Replication.spectrum_copies onto,← spectrum_eq,← map_row]
  change spectrum (((row M).map (read ℚ (Subtype.val : X → E))).map (read ℚ g)) = _
  rw [← Submodule.map_comp]
  rfl

omit [Fintype E] in
private lemma project_eq {X Y : Set E} [i : Fintype X] [j : Fintype Y]
    {U : RationalSpace E} (h : X = Y) (a : Powers (proj U X) p) : Powers (proj U Y) p := by
  subst Y
  cases Subsingleton.elim i j
  exact a

end threeTerminalsAndTheMinorSet_aux_product

namespace threeTerminalsAndTheMinorSet_aux_parts

open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_product threeTerminalsAndTheMinorSet_aux_normal

variable {n : ℕ} {S : TUBlocks n} {D : ∀ i, Description S i} {C C' : Finset (Fin S.v)}

def Touch (S : TUBlocks n) (C : Finset (Fin S.v)) (i : Fin S.t) :=
  ∃ u ∈ C, ((S.Λ i).sign u).isSome

def adj (S : TUBlocks n) (u w) := ∃ e, S.linkGraph.Joins e u w

private lemma rev {u w} (a : Relation.ReflTransGen (adj S) u w) :
    Relation.ReflTransGen (adj S) w u := by
  induction a with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨e,h⟩ := edge
    exact .head ⟨e,h.elim Or.inr Or.inl⟩ ih

lemma part (h : C ∈ components S) {u} (hu : u ∈ C) :
    ∀ w, w ∈ C ↔ Relation.ReflTransGen (adj S) u w := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have a : Relation.ReflTransGen (adj S) j u := (mem_filter.mp hu).2
  intro w
  exact ⟨fun hw ↦ (rev a).trans (mem_filter.mp hw).2,
    fun hw ↦ mem_filter.mpr ⟨mem_univ _,a.trans hw⟩⟩

private lemma same (h : C ∈ components S) (h' : C' ∈ components S)
    {u} (a : u ∈ C) (b : u ∈ C') : C = C' := by
  ext w; rw [part h a,part h' b]

private lemma cover (S : TUBlocks n) (u : Fin S.v) : ∃ C ∈ components S, u ∈ C :=
  ⟨_,mem_image_of_mem _ (mem_univ u),mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩

lemma link {i : Fin S.t} {a b : ℤˣ} {u w}
    (hu : (S.Λ i).sign u = some a) (hw : (S.Λ i).sign w = some b) (ne : u ≠ w) :
    ∃ e, S.linkGraph.Joins e u w ∧ S.linkGraph.σ e = a*b := by
  rcases lt_or_gt_of_ne ne with l|l
  · refine ⟨⟨⟨.inl i,u,w,a,-b⟩,l,hu,by simpa using hw⟩,.inl ⟨rfl,rfl⟩,?_⟩
    change -(a * -b) = _
    simp
  refine ⟨⟨⟨.inl i,w,u,b,-a⟩,l,hw,by simpa using hu⟩,.inr ⟨rfl,rfl⟩,?_⟩
  change -(b * -a) = _
  simp [mul_comm]

lemma within (h : C ∈ components S) {i} (hi : Touch S C i)
    {u} (hu : ((S.Λ i).sign u).isSome) : u ∈ C := by
  obtain ⟨w,hw,sw⟩ := hi
  by_cases e : w = u
  · exact e ▸ hw
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp sw
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨r,hr,_⟩ := link ha hb e
  exact (part h hw u).mpr (.single ⟨r,hr⟩)

private lemma member (sys : System S) {i e} (he : e ∈ S.part i) :
    e ∈ componentColumns S C ↔ Touch S C i := by
  constructor
  · rintro ⟨j,hj,a⟩
    have eq : j = i := by by_contra ne; exact disjoint_left.mp (sys.1.2.1 ne) hj he
    exact eq ▸ a
  exact fun a ↦ ⟨i,he,a⟩

private lemma separation (sys : System S) (h : C ∈ components S)
    (h' : C' ∈ components S) (ne : C ≠ C') :
    Disjoint (componentColumns S C) (componentColumns S C') := by
  apply Set.disjoint_left.mpr
  rintro e ⟨i,he,u,hu,hs⟩ h₁
  exact ne (same h h' hu (within h' ((member sys he).mp h₁) hs))

private lemma supported (good : ∀ i, (D i).Valid) {i j} (hj : j ∈ S.part i)
    (u : Fin S.v) (hu : ¬ ((S.Λ i).sign u).isSome) : S.P u j = 0 := by
  let B := (D i).B
  have desc := (good i).1
  have eq (k) : B.a k u = 0 := by
    have e := desc.2.1
    change (if B.r = 0 then _ else _) at e
    split at e
    · rw [show B.a = 0 from e.2]; rfl
    have hk : B.a k ∈ (S.Λ i).entries := by rw [← e.2]; exact Set.mem_range_self _
    rcases hk with ⟨_,a⟩|⟨w,s,hw,eq⟩
    · rw [a]; rfl
    have ne : u ≠ w := fun he ↦ hu (by simp [he,hw])
    simp [eq,signedUnit,ne]
  change S.coupling i u ⟨j,hj⟩ = _
  rw [desc.2.2.2.2.1]
  change (differences B.a * B.A) u _ = _
  simp [Matrix.mul_apply,differences,eq]

private lemma closed (sys : System S) (good : ∀ i, (D i).Valid) (h : C ∈ components S) :
    Closed (S.space false) (componentColumns S C) := by
  apply closed_rows (S.M.fromRows S.P)
  intro j
  cases j with
  | inl j =>
    obtain ⟨i,hi⟩ := sys.1.2.2 j
    by_cases a : Touch S C i
    · exact .inr fun e he ↦ hi e fun m ↦ he ((member sys m).mpr a)
    exact .inl fun e he ↦ hi e fun m ↦ a ((member sys m).mp he)
  | inr u =>
    by_cases hu : u ∈ C
    · right
      intro e he
      obtain ⟨i,hi⟩ := sys.2.1 e
      exact supported good hi u fun m ↦ he ⟨i,hi,u,hu,m⟩
    left
    rintro e ⟨i,hi,t⟩
    exact supported good hi u fun m ↦ hu (within h t m)

private def blank (S : TUBlocks n) : Set (Fin n) :=
  {e | ∀ C ∈ components S, e ∉ componentColumns S C}

private lemma empty_factor (sys : System S) (good : ∀ i, (D i).Valid) :
    Powers (proj (S.space false) (blank S)) 0 := by
  let f := Subtype.val (p := fun e ↦ e ∈ blank S)
  have off (u) (j : blank S) : S.P u j = 0 := by
    obtain ⟨i,hi⟩ := sys.2.1 j
    obtain ⟨C,h,hu⟩ := cover S u
    exact supported good hi u fun a ↦ j.property C h ⟨i,hi,u,hu,a⟩
  have rows : proj (S.space false) (blank S) = row (S.M.submatrix id f) := by
    change (row (S.M.fromRows S.P)).map (read ℚ f) = _
    rw [map_row]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro y ⟨j|u,rfl⟩
      · exact Submodule.subset_span ⟨j,rfl⟩
      suffices (overQ ((S.M.fromRows S.P).submatrix id f)).row (.inr u) = 0 by
        rw [this]; exact Submodule.zero_mem _
      ext e
      simp [Matrix.row,overQ,f,off]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨.inl j,rfl⟩
  rw [rows]
  exact unit ((private_tu sys).submatrix _ _)

lemma combineAll (sys : System S) (good : ∀ i, (D i).Valid)
    (spec : ∀ C ∈ components S, Powers (proj (S.space false) (componentColumns S C))
      (exponent S C)) :
    Powers (S.space false) (∑ C ∈ components S, exponent S C) := by
  let F (T : Finset (Finset (Fin S.v))) : Set (Fin n) :=
    {j | j ∈ blank S ∨ ∃ C ∈ T, j ∈ componentColumns S C}
  have whole : F (components S) = Set.univ := by
    ext j
    simp [F,blank]
    exact or_iff_not_imp_left.mpr (by push Not; exact id)
  apply threeTerminalsAndTheMinorSet_aux_product.all
  suffices aux : ∀ T ⊆ components S,
      Powers (proj (S.space false) (F T)) (∑ C ∈ T, exponent S C) by
    have h := aux _ (Subset.refl _)
    exact project_eq whole h
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have e : F ∅ = blank S := by ext; simp [F]
    rw [sum_empty]
    exact project_eq e.symm (empty_factor sys good)
  | @insert C T hc ih =>
    intro sub
    have a := sub (mem_insert_self C T)
    have b := insert_subset_iff.mp sub
    have split : F (insert C T) = componentColumns S C ∪ F T := by
      ext j
      simp [F]
      tauto
    have disj : Disjoint (componentColumns S C) (F T) := by
      apply Set.disjoint_left.mpr
      rintro j hj (h|⟨C',h',e⟩)
      · exact h C a hj
      exact Set.disjoint_left.mp (separation sys a (b.2 h') (fun t ↦ hc (t.symm ▸ h'))) hj e
    rw [Finset.sum_insert hc]
    exact project_eq split.symm
      (threeTerminalsAndTheMinorSet_aux_product.join (closed sys good a) disj (spec C a) (ih b.2))

end threeTerminalsAndTheMinorSet_aux_parts

namespace threeTerminalsAndTheMinorSet_aux_substitution

open Approx Shared
open threeTerminalsAndTheMinorSet_aux_parts threeTerminalsAndTheMinorSet_aux_product
open threeTerminalsAndTheMinorSet_aux_local (block)
open RowSpectrum (stackRows mapRows minorMagnitudes sameSpectrum)

variable {n : ℕ} {S : TUBlocks n} (D : ∀ i, Description S i) (C : Finset (Fin S.v))

abbrev I := {i // Touch S C i}

private abbrev Y (i : I C) := ↥(S.part i.val)

abbrev B (i : I C) := block (D i).B

private abbrev X := (Σ i : I C, Y C i) ⊕ Empty

abbrev Z := (Σ i : I C, Fin (portCount (B D C i).r)) ⊕ Empty

private def original : X C → Fin n
  | .inl x => x.2.val
  | .inr x => x.elim

private lemma originals : Set.range (original C) = componentColumns S C := by
  ext e
  constructor
  · rintro ⟨⟨i,j⟩|j,rfl⟩
    · exact ⟨i.val,j.property,i.property⟩
    exact j.elim
  rintro ⟨i,hi,a⟩
  exact ⟨.inl ⟨⟨i,a⟩,⟨e,hi⟩⟩,rfl⟩

private def Q : Matrix (Fin S.v) (Channels (B D C) Empty) ℤ :=
  Matrix.of fun u ↦ Sum.elim (fun j ↦ differences (D j.1.val).B.a u j.2) Empty.elim

def N := Q D C * intervalSum (B D C) Empty

private lemma blockQ (i : I C) :
    substitutingTerminalCoordinates_aux_channel (B D C) (Q D C) i =
      differences (D i).B.a := rfl

lemma blockN (i : I C) (t : Fin (portCount (D i).B.r)) :
    (N D C).col (.inl ⟨i,t⟩) = (differences (D i).B.a * J (D i).B.r).col t := by
  have e := substitutingTerminalCoordinates_aux_diag (B D C) (Q D C)
    (fun i ↦ J (B D C i).r) i
  rw [blockQ] at e
  exact congrArg (fun M ↦ M.col t) e

private lemma coupling (good : ∀ i, (D i).Valid) :
    S.P.submatrix id (original C) = Q D C * terminalRows (B D C) Empty := by
  ext u e
  cases e with
  | inr e => exact e.elim
  | inl e =>
    obtain ⟨i,j⟩ := e
    have eq := substitutingTerminalCoordinates_aux_diag (B D C) (Q D C)
      (fun i ↦ (B D C i).A) i
    rw [blockQ] at eq
    exact (congrArg (fun M ↦ M u j) (good i).1.2.2.2.2.1).trans
      (congrArg (fun M ↦ M u j) eq.symm)

private lemma own (sys : System S) (good : ∀ i, (D i).Valid) (i : Fin S.t)
    (u : Fin (D i).B.p) (k : I C) (j : Y C k) (ne : i ≠ k.val) :
    S.M ((D i).index u) j.val = 0 := by
  rw [(good i).2.1,dite_eq_right (Finset.disjoint_left.mp (sys.1.2.1 ne.symm) j.property)]

private lemma privateRows (sys : System S) (charts : Charts S D) :
    row (S.M.submatrix id (original C)) = row (privateCharts (B D C) Empty) := by
  let : DecidableEq (I C) := fun i j ↦ Classical.propDecidable (i = j)
  have eq (i : I C) (u : Fin (D i).B.p) :
      (overQ (S.M.submatrix id (original C))).row ((D i).index u) =
      (overQ (privateCharts (B D C) Empty)).row ⟨i,u⟩ := by
    funext e
    cases e with
    | inr e => exact e.elim
    | inl e =>
      obtain ⟨k,j⟩ := e
      apply congrArg (fun z : ℤ ↦ (z : ℚ))
      change S.M ((D i).index u) j.val =
        Matrix.blockDiagonal' (fun a ↦ (B D C a).T) ⟨i,u⟩ ⟨k,j⟩
      by_cases h : i = k
      · subst k
        rw [(charts.2.1 _).2.1,dite_eq_left j.property]
        exact (blockDiagonal'_apply_eq (fun a ↦ (B D C a).T) i u j).symm
      exact (own D C sys charts.2.1 _ _ _ _ (fun e ↦ h (Subtype.ext e))).trans
        (blockDiagonal'_apply_ne (fun a ↦ (B D C a).T) u j h).symm
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨⟨i,u⟩,rfl⟩ := charts.1.2 a
    by_cases h : Touch S C i
    · exact Submodule.subset_span ⟨⟨⟨i,h⟩,u⟩,(eq ⟨i,h⟩ u).symm⟩
    suffices (overQ (S.M.submatrix id (original C))).row ((D i).index u) = 0 by
      change (overQ (S.M.submatrix id (original C))).row ((D i).index u) ∈ row _
      rw [this]; exact Submodule.zero_mem _
    funext e
    cases e with
    | inr e => exact e.elim
    | inl e =>
      obtain ⟨k,j⟩ := e
      have ne : i ≠ k.val := fun e ↦ h (e.symm ▸ k.property)
      exact Int.cast_eq_zero.mpr (own D C sys charts.2.1 i u k j ne)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,u⟩,rfl⟩
  exact Submodule.subset_span ⟨_,eq i u⟩

/-- Restrict the concatenated differences to independent rows for Lemma 10.7.
Restoring dependent rows on either side leaves the two row spaces unchanged. -/
lemma substitute (sys : System S) (charts : Charts S D)
    (shape : ∀ i, (block (D i).B).Good) :
    spectrum (proj (S.space false) (componentColumns S C)) = spectrum (row (N D C)) := by
  obtain ⟨k,f,pres⟩ := Cap.exists_presentation_submatrix (Q D C)
  let A := (Q D C).submatrix f id
  have lift {E : Type} (T : Matrix (Channels (B D C) Empty) E ℤ) :
      row (Q D C * T) = row (A * T) := by
    have e : row (Q D C) = row A := pres.2.symm
    have h := congrArg (fun U : RationalSpace (Channels (B D C) Empty) ↦
      U.map ((overQ T).vecMulLinear.comp (read ℚ id))) e
    rw [mapRows,mapRows] at h
    exact h
  have arg := substitutingTerminalCoordinates (B D C) (fun i ↦ shape i) A pres.1
  let : DecidableEq (I C) := fun i j ↦ Classical.propDecidable (i = j)
  have spec := sameSpectrum _ _ arg.1 arg.2.2
  change spectrum (proj (row (S.M.fromRows S.P)) (componentColumns S C)) = _
  rw [restrict_spec _ _ (originals C)]
  have st : (S.M.fromRows S.P).submatrix id (original C) =
      (S.M.submatrix id (original C)).fromRows (S.P.submatrix id (original C)) := by
    ext (a|a) j <;> rfl
  rw [st]
  rw [stackRows,privateRows D C sys charts,coupling D C charts.2.1,
    lift,← stackRows,N,lift]
  exact spec

end threeTerminalsAndTheMinorSet_aux_substitution
end GroupOptimization.DeltaModularIP
end

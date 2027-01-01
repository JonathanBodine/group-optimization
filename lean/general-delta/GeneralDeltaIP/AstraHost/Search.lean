import GeneralDeltaIP.AstraHost.Cut

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

open BinaryMatroids findingSeparation_aux_search IP.Greedy IP.Near

variable {d n k : ℕ} {A : Mat ℚ d n} {X : Finset (Fin n)}

def pick (A : Mat ℚ d n) (k : ℕ) (xs : List (Finset (Fin n))) : Finset (Fin n) :=
  (xs.find? fun X : Finset (Fin n) ↦ decide (Sep A k X)).getD ∅

def cut (A : Mat ℚ d n) (k : ℕ) := pick A k (list (matroid A) id)

theorem cut_ok (hk : k ≤ 2) (min : Earlier A k) :
    Sep A k (cut A k) ∨ (cut A k = ∅ ∧ ∀ X, ¬ Sep A k X) := by
  unfold cut pick
  cases h : (list (matroid A) id).find? fun X : Finset (Fin n) ↦ decide (Sep A k X) with
  | some D =>
    have t := List.find?_some h
    exact .inl (of_decide_eq_true t)
  | none =>
    refine .inr ⟨rfl,fun X hX ↦ ?_⟩
    obtain ⟨Y,hy,he⟩ := find_trial hk min hX
    exact (List.find?_eq_none.mp h _ hy) (decide_eq_true he)

section
variable {Ω : Type*} {E : Env Ω} {d n k : Ω → ℕ}
  {A : ∀ u, Mat ℚ (d u) (n u)} {X L R : ∀ u, Finset (Fin (n u))}

theorem rkCode (a : SP E (fun u ↦ .mat (A u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .idx (rk (A u) (X u))) :=
  (a.pickColumns (hx.orderedIndices (fun _ ↦ rfl))).matrixRank.congr
    fun u ↦ congrArg Value.idx (rk_cols (A u) _).symm

theorem orderCode (a : SP E (fun u ↦ .mat (A u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .idx (order (A u) (X u))) :=
  ((rkCode a hx).add (rkCode a hx.findingSeparation_aux_otherShore)).sub a.matrixRank

theorem sepCode (a : SP E (fun u ↦ .mat (A u))) (hk : SP E (fun u ↦ .idx (k u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .bit (decide (Sep (A u) (k u) (X u)))) :=
  ((hk.lt (rkCode a hx)).conj ((hk.lt (rkCode a hx.findingSeparation_aux_otherShore)).conj
    ((orderCode a hx).eq hk))).iff fun _ ↦ Iff.rfl

theorem optimumCode (a : SP E (fun u ↦ .mat (A u)))
    (hl : SP E (fun u ↦ .mask (L u))) (hr : SP E (fun u ↦ .mask (R u))) :
    SP E (fun u ↦ .mask (Schrijver.solve (n u) (score (matroid (A u)) id (L u) (R u)))) := by
  have idx : SP E (fun u ↦ .indices (fun i : Fin (n u) ↦ i.val)) :=
    hl.len.vec fun _ _ h ↦ h
  obtain ⟨_,he⟩ := Evaluates.build (f := fun u ↦ score (matroid (A u)) id (L u) (R u))
    hl.len fun l _ hx ↦ ((orderCode (a.pull l)
      ((idx.pull l).findingSeparation_aux_stageShore (hl.pull l) (hr.pull l) hx)).castQ).congr
      fun _ ↦ by rw [order_rep (ground _) (represents _)]; rfl
  exact Schrijver.program hl.len he fun _ ↦ findingSeparation_aux_submodular (ground _)

theorem listCode (a : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .mask (list (matroid (A u)) id)) := by
  have idx : SP E (fun u ↦ .indices (fun i : Fin (n u) ↦ i.val)) :=
    hn.vec fun _ _ h ↦ h
  have ht := hn.findingSeparation_aux_guessWords 3
  refine (ht.product ht).listMap (f := fun u ↦ trial (matroid (A u)) id)
    (d := fun _ ↦ Value.mask) ?_
  intro F l hp
  have h := idx.pull l
  have hl := h.len.findingSeparation_aux_markedRows hp.fst
  have hr := h.len.findingSeparation_aux_markedRows hp.snd
  exact h.findingSeparation_aux_stageShore hl hr (optimumCode (a.pull l) hl hr)

theorem cutCode (a : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hk : SP E (fun u ↦ .idx (k u))) : SP E (fun u ↦ .mask (cut (A u) (k u))) := by
  refine (listCode a hn).select (g := fun u xs ↦ .mask (pick (A u) (k u) xs)) hn.empty ?_ ?_
  · intro u x xs
    simp only [pick,List.find?_cons]
    split
    · exact .inr ⟨le_rfl,le_rfl⟩
    exact .inl rfl
  intro D l x xs hx hy
  have h := sepCode (a.pull l) (hk.pull l) hx
  refine (h.ite hx hy).congr fun i ↦ ?_
  simp only [pick,List.find?_cons]
  split <;> rename_i h <;> simp [h]
end

theorem search : Search := by
  have a : Binary Request.src Request.src := Act.arg _ rfl
  have c : Binary Request.src (fun i ↦ .mask (cut i.A i.k)) :=
    Binary.map a.fst a.snd fun _ h ↦ cutCode (A := Request.A) h.snd.snd h.fst h.snd.fst
  apply bitRun_iff.mpr
  refine Procedure.iff_binary.mpr ⟨_,c,fun i ↦ ?_⟩
  rcases cut_ok i.small i.minimal with h|⟨e,h⟩
  · exact .inl ⟨_,h,rfl⟩
  exact .inr ⟨h,congrArg Value.mask e⟩

end GroupOptimization.GeneralDeltaIP.Astra.Host

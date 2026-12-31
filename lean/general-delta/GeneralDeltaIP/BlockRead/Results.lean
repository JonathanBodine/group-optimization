import GeneralDeltaChallenges.PairPricing
import GeneralDeltaIP.PanelRead.Code
import GeneralDeltaIP.ThinTransport.Results

/-! # Reading both block targets from the original equations

Use a panel without additional branch rows. Both blocks are read at
one pivot, without clipping either reading. Correctness is needed
only when the original right side has an integral preimage.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Matrix Cap GroupSFM GroupSFM.Machine TrimodularIP.Margin Panel.PivotRead

private def reader (J : Base) (A : Duo J.n) : Panel :=
  ⟨⟨J.n, (A.part false).h, (A.part true).h, J.L,
    (A.part false).T, (A.part true).T, 0, 0, 0, J.extra⟩,
    J.h, 0, J.T, J.f, 0⟩

private theorem reader_matrix (J : Base) (A : Duo J.n) : (reader J A).A = J.T := by
  ext i j
  exact congrFun (Fin.append_left J.T (0 : Fin 0 → Fin J.n → ℤ) i) j

private theorem reader_rhs (J : Base) (A : Duo J.n) : (reader J A).rhs 0 = J.f :=
  funext fun i ↦ Fin.append_left J.f (0 : Fin 0 → ℤ) i

private theorem reader_valid {J : Base} {A : Duo J.n}
    (full : LinearIndependent ℚ (overQ J.T).row) (space : rowSpace J.T = A.space) :
    (reader J A).Valid 0 0 := by
  refine ⟨le_rfl, fun a ↦ Fin.elim0 a, ?_, ?_⟩
  · rw [reader_matrix]
    exact full
  intro x
  rw [reader_matrix]
  constructor
  · intro hx
    exact ⟨int_combined_kernel_mono ((le_sup_left.trans space.ge).trans le_sup_left) hx hx,
      int_combined_kernel_mono ((le_sup_right.trans space.ge).trans le_sup_left) hx hx⟩
  · exact fun h ↦ int_combined_kernel_mono space.le h.1 h.2

theorem targets {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {A : ∀ i, Duo (J i).n} {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (space : ∀ i, rowSpace (J i).T = (A i).space)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (parts : Binary src (fun i ↦ (A i).input)) :
    ∃ u : ∀ i d, Fin ((A i).part d).h → ℤ,
      (∀ d, Binary src (fun i ↦ .integerVector (u i d))) ∧
      ∀ i (x : Fin (J i).n → ℤ), (J i).T *ᵥ x = (J i).f →
        ∀ d, ((A i).part d).T *ᵥ x = u i d := by
  let D := fun i ↦ reader (J i) (A i)
  have h : ∀ i, (D i).Valid 0 0 := fun i ↦ reader_valid (full i) (space i)
  let u := fun i d ↦ Panel.PivotRead.recover (h i) 0 ((A i).part d).T
  have both : Binary src (fun i ↦ .pair (.integerVector (u i false))
      (.integerVector (u i true))) := by
    refine Binary.integer arg.fst (arg.snd.fst.pair parts) fun E hs g ↦ ?_
    have ha : SP E (fun i ↦ .integerMatrix (D i).A) :=
      g.fst.fst.congr fun i ↦ congrArg Value.integerMatrix (reader_matrix (J i) (A i)).symm
    have hb : SP E (fun i ↦ .integerVector ((D i).rhs 0)) :=
      g.fst.snd.congr fun i ↦ congrArg Value.integerVector (reader_rhs (J i) (A i)).symm
    exact readCode (v := fun _ ↦ 0) h hs g.snd.fst.len ha hb
      g.snd.snd.fst.fst g.snd.snd.snd.fst
  refine ⟨u, ?_, ?_⟩
  · rintro (_ | _)
    · exact both.fst
    · exact both.snd
  intro i x hx d
  have hz : (D i).A *ᵥ x = (D i).rhs 0 := by
    unfold D
    rw [reader_matrix, reader_rhs]
    exact hx
  refine (recover_eq (h i) 0 ((A i).part d).T ?_ x hz).symm
  intro z hzero
  cases d
  · exact (((h i).same z).mp hzero).1
  · exact (((h i).same z).mp hzero).2

end GroupOptimization.GeneralDeltaIP.Gain.Duo

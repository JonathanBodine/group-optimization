import GroupOptimization.DeltaModularIP.GraphicHostReduction.FindingSeparationsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open GroupSFM findingSeparation_aux_search IP.Greedy BinaryMatroids

variable {Ω : Type*} {E : Env Ω} {d n k : Ω → ℕ}
    {A : ∀ u, Matrix (Fin (d u)) (Fin (n u)) ℚ} {X L R : ∀ u, Finset (Fin (n u))}

variable {B : ∀ u, Finset (Fin (n u))}

private def findingSeparations_aux_data {d n : ℕ} (A : Fin n → IP.Fractions d) (k : ℕ) :=
  Value.pair (.idx k) (.pair (.idx d) (.vec n fun j ↦ .fractions (A j)))

private theorem findingSeparations_aux_program {B : ∀ u, Fin (n u) → IP.Fractions (d u)}
    (src : SP E (fun u ↦ findingSeparations_aux_data (B u) (k u))) :
    SP E (fun u ↦ findingSeparations_aux_result (vectors (B u)) (k u)) := by
  have input : SP E (fun u ↦ Value.pair (.idx (k u)) (.pair (.idx (d u))
      (.vec (n u) fun j ↦ .fractions (B u j)))) := src
  have cols := input.snd.snd
  have h : SP E (fun u ↦ .mat (vectors (B u))ᵀ) := by
    refine cols.len.vec fun F l hj ↦ ?_
    exact Run.fractionValues (w := fun i : Steps n ↦ B i.1 i.2)
      ((cols.pull l).get (i := Sigma.snd) hj)
  exact findingSeparations_aux_searchProgram (A := fun u ↦ vectors (B u))
    (h.transposed input.snd.fst) cols.len input.fst

end

/-- Lemma F.4 (Finding separations). For k ≤ 2 with no smaller separation, find
one of order k in polynomial bit time or correctly report that none exists.
The first bit reports success. On success the second field is the mask of X. -/
theorem findingSeparations :
    ∃ (q : Program) (a e : ℕ), ∀ {d h : ℕ} (A : Fin h → IP.Fractions d) (k : ℕ),
      let C := vectors A
      Function.Injective C.col → k ≤ 2 → NoneBelow C k →
      BitRun q a e (d + h) (.pair (.idx k) (.pair (.idx d) (.vec h fun j ↦ .fractions (A j))))
        fun out ↦ (out = GroupConstrainedIP.noResult ∧ ∀ X, ¬ Separation C k X) ∨
          ∃ X, out = GroupConstrainedIP.withResult (.mask X) ∧ Separation C k X := by
  let Ω := Σ d h : ℕ, (Fin h → IP.Fractions d) × Fin 3
  let d : Ω → ℕ := Sigma.fst
  let n : Ω → ℕ := fun u ↦ u.2.1
  let A : ∀ u, Fin (n u) → IP.Fractions (d u) := fun u ↦ u.2.2.1
  let k : Ω → ℕ := fun u ↦ u.2.2.2.val
  let N := fun u ↦ d u + n u
  let src := fun u ↦ findingSeparations_aux_data (A u) (k u)
  have words : Time N (fun u ↦ (src u).words) := by
    have hd : Time N d := Small.base.mono fun u ↦ Nat.le_add_right _ _
    have hn : Time N n := Small.base.mono fun u ↦ Nat.le_add_left _ _
    have hk : Time N (fun u ↦ (Value.idx (k u)).words) :=
      (Small.const 3).mono fun u ↦ u.2.2.2.isLt
    refine WordCost.pair hk (WordCost.pair (hd.add (.const 1)) ?_)
    exact WordCost.vec hn (WordCost.fractions (hd.pull (Sigma.fst : Steps n → Ω)))
  let E : Env Ω := ⟨fun _ ↦ silent,N,src,fun u B ↦ (start (src u)).width ≤ B,
    words,Small.budget fun _ _ h ↦ le_trans (le_max_right _ _) h⟩
  have prog := findingSeparations_aux_program (B := A) (k := k) (Run.arg E)
  obtain ⟨q,t,run,⟨a,ht⟩,e,hb⟩ := Seed.Integral.simulated (prog.integer fun _ ↦ rfl)
  refine ⟨.code q,a,e,?_⟩
  intro r h B j C distinct hj prior
  let u : Ω := ⟨r,h,B,⟨j,Nat.lt_succ_of_le hj⟩⟩
  refine ⟨t u,_,.code (run u),(Seed.Integral.noCalls (run u)).1,?_,?_,
    findingSeparations_aux_correct C distinct hj prior⟩
  · exact ht u (start (src u)).width trivial
  · exact hb u _ le_rfl

end GroupOptimization.DeltaModularIP
end

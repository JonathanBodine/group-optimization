import GeneralDeltaIP.FlowPiece.Center

/-! # Reading affordable fresh placements and their signs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

open Finset GainGraphs GroupSFM GroupSFM.Machine ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n r g P M B : ℕ}
  {J : Instance G} {E : Type} {R : J.Roots E} {A : Atlas J.n G}
  {b : ℚ} {H : AddSubgroup G}
  {o x y z : State (Fin J.n)} {X Y : Finset (State (Fin J.n))}

namespace Code

open GroupConstrainedIP Stable TrimodularIP.Margin Certificates Terminals

variable {Ω : Type} {F : Env Ω} {n : Ω → ℕ} {e : Fin g ≃ G}
  {A : ∀ i, Atlas (n i) G}
  {X Y D : ∀ i, Finset (State (Fin (n i)))}
  {v : ∀ i, Fin (n i)} {o : ∀ i, State (Fin (n i))} {σ : Ω → G}

omit [AddCommGroup G] in
theorem low (data : SP F (fun i ↦ (A i).input e))
    (key : SP F (fun i ↦ .idx (v i).val)) (a : Bool) :
    SP F (fun i ↦ .bit (decide ((A i).y (v i,a) < 1/16))) := by
  have toll := nodeRead (f := fun i x ↦ .rat ((A i).y x))
    (o := fun i ↦ (v i,a)) data.fst (WalkLP.nodeKey key a)
  exact (toll.ltQ ((Run.oneQ F).divQ (Run.const F 16).castQ
    fun _ ↦ by norm_num)).iff fun _ ↦ by norm_num

omit [AddCommGroup G] in
theorem fresh (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (key : SP F (fun i ↦ .idx (v i).val)) :
    SP F (fun i ↦ .bit (decide ((A i).Fresh (X i) (Y i) (v i)))) := by
  have tx := (test x key false).conj (test x key true)
  have ty := (test y key false).conj (test y key true)
  exact (tx.conj (ty.neg.conj ((low data key false).conj
    (low data key true)))).iff fun _ ↦ by simp [Fresh,Bool.forall_bool]

variable {T : ∀ i, Path (n i)} {k : Ω → Fin 3}

omit [AddCommGroup G] in
theorem oneSign (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (row : SP F (fun i ↦ .integerVector (pathMatrix (T i) (k i))))
    (key : SP F (fun i ↦ .idx (v i).val)) (d s : Bool) :
    SP F (fun i ↦ .bit (decide (T i (k i) = some (v i,s) ∧
      (A i).Fresh (X i) (Y i) (v i) ∧ ((v i,s) ∈ X i \ Y i ↔ d = true)))) := by
  have sign : SP F (fun _ ↦ .rat (Box.act s 1 : ℤ)) := by
    cases s
    · exact (Run.oneQ F).negQ.congr fun _ ↦ by simp [Box.act]
    exact (Run.oneQ F).congr fun _ ↦ by simp [Box.act]
  have atV := ((row.entry key).eqQ sign).iff
    (B := fun i ↦ T i (k i) = some (v i,s)) fun _ ↦ by simp [pathMatrix_some]
  have testS := test (difference x y) key s
  cases d
  · exact (atV.conj ((fresh data x y key).conj testS.neg)).iff fun _ ↦ by simp
  exact (atV.conj ((fresh data x y key).conj testS)).iff fun _ ↦ by simp

omit [AddCommGroup G] in
theorem flag (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (paths : SP F (fun i ↦ .integerMatrix (pathMatrix (T i))))
    (idx : SP F (fun i ↦ .idx (k i).val)) (d : Bool) :
    SP F (fun i ↦ .bit (decide ((A i).Flag (X i) (Y i) (T i) (k i) d))) := by
  have row := paths.get idx
  refine (row.len.any (R := fun i v ↦ ∃ s, T i (k i) = some (v,s) ∧
    (A i).Fresh (X i) (Y i) v ∧ ((v,s) ∈ X i \ Y i ↔ d = true)) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have each := oneSign (T := fun i : Steps n ↦ T i.1) (k := fun i : Steps n ↦ k i.1)
    (data.pull l) (x.pull l) (y.pull l) (row.pull l) j d
  exact ((each false).disj (each true)).iff fun _ ↦ by simp [Bool.exists_bool]

omit [AddCommGroup G] in
theorem maskCode (num : SP F (fun i ↦ .idx (n i)))
    (data : SP F (fun i ↦ (A i).input e))
    (x : SP F (fun i ↦ (number (n i)).bits (X i)))
    (y : SP F (fun i ↦ (number (n i)).bits (Y i)))
    (paths : SP F (fun i ↦ .integerMatrix (pathMatrix (T i)))) :
    SP F (fun i ↦ .mask ((A i).mask (X i) (Y i) (T i))) := by
  have pair := paired num (difference x y)
  refine paths.len.mask fun K l j ↦ ?_
  let O := Steps (fun _ : Ω ↦ 3)
  have part (d : Bool) : SP K (fun i : O ↦ .bit (decide (
      (A i.1).Flag (X i.1) (Y i.1) (T i.1) i.2 d ∧ (Paired (X i.1 \ Y i.1) ∨
      ∃ k, k ≠ i.2 ∧ (A i.1).Flag (X i.1) (Y i.1) (T i.1) k d)))) := by
    have ok := flag (T := fun i : O ↦ T i.1) (data.pull l) (x.pull l) (y.pull l)
      (paths.pull l) j d
    refine (ok.conj ((pair.pull l).disj ((Run.const K 3).any (R := fun (i : O) k ↦
      k ≠ i.2 ∧ (A i.1).Flag (X i.1) (Y i.1) (T i.1) k d) ?_))).iff fun _ ↦ Iff.rfl
    intro _ u k
    have f := u.trans l
    have ok' := flag (T := fun i : Steps (fun _ : O ↦ 3) ↦ T i.1.1)
      (data.pull f) (x.pull f) (y.pull f) (paths.pull f) k d
    exact ((k.eqFin (j.pull u)).neg.conj ok').iff fun _ ↦ Iff.rfl
  exact ((part false).disj (part true)).iff fun _ ↦ by simp [mask,Bool.exists_bool]

end Code

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Atlas

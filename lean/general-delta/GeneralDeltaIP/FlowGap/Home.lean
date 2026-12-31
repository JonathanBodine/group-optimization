import GeneralDeltaIP.FlowGap.Tilt

/-! # Selecting the entries with the original key and cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

open private Wire.sameTriple from GeneralDeltaIP.FlowTables.MenuCode

omit [AddCommGroup G] in
theorem homeCode (arg : SP E (fun i ↦ (J i).input e)) :
    SP E (fun i ↦ masks (J i).T (J i).home) := by
  have ms := arg.fst.snd
  refine ms.len.vec fun _ h j ↦ ?_
  have menu := (ms.pull h).get (i := fun i ↦ i.2) j
  have idx := (arg.snd.fst.pull h).get (i := fun i ↦ i.2) j
  have home := menu.get (i := fun i ↦ (J i.1).x i.2) idx
  refine menu.len.mask fun _ l k ↦ ?_
  have item := (menu.pull l).get (i := fun i ↦ i.2) k
  have same := Wire.sameTriple item.fst (home.fst.pull l)
  exact (same.conj (item.snd.snd.eqQ (home.snd.snd.pull l))).iff fun _ ↦ by
    simp [Instance.home]

theorem home_opt {K : Instance G} {v : K.Word} (h : Quoted K.A K.T (total K.A K.T K.x) K.x K.q)
    (m : ∀ i, v i ∈ K.home i) (a : mark K.T v = K.a) :
    answer K.A K.T (total K.A K.T K.x) K.a True v := by
  have eq (i) := (mem_filter.mp (m i)).2
  have b : total K.A K.T v = total K.A K.T K.x :=
    sum_congr rfl fun i _ ↦ congrArg (emit (K.A i)) (eq i).1
  have w : cost K.T v = cost K.T K.x := sum_congr rfl fun i _ ↦ (eq i).2
  exact ⟨fun _ ↦ ⟨b,a⟩,fun y hy _ ↦ ⟨trivial,w.trans_le (h.best y hy)⟩⟩

theorem gap_of_no_home {K : Instance G}
    (h : Quoted K.A K.T (total K.A K.T K.x) K.x K.q)
    (s : Separated K.A K.T (total K.A K.T K.x) K.x)
    (no : ∀ y, (∀ i, y i ∈ K.home i) → mark K.T y = K.a → False) :
    ∀ y, K.feasible y → 0 < K.excess y := by
  intro y hy
  refine mul_pos h.pos (sub_pos.mpr (lt_of_not_ge fun le ↦ ?_))
  exact no y (fun i ↦ mem_filter.mpr ⟨mem_univ _,s y hy.1 le i⟩) hy.2

end GroupOptimization.GeneralDeltaIP.Flow.Tables

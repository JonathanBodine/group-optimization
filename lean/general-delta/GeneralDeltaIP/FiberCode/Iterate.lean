import TrimodularIP.RepresentativeCode.Iterate
import TrimodularIP.SearchCode.Compose

/-! # Counted binary-time loops with relational updates

A single body handles all admissible states, including states outside
the eventual trajectory. This allows each LP or optimization reply to
be specified by a predicate rather than a canonical tie-breaking rule.
The walk is the one from the trimodular representative algorithm.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine
open TrimodularIP.Margin TrimodularIP.RepresentativeCode

theorem binaryIterate {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : Ω → ℕ → Type}
    {enc : ∀ u k, X u k → Value} {init : ∀ u, X u 0}
    (count : Binary src (fun u ↦ .idx (n u))) (start : Binary src (fun u ↦ enc u 0 (init u)))
    (store : Time (fun i : States n X ↦ size (src i.1.1))
      (fun i ↦ size (enc i.1.1 i.1.2.val i.2)))
    (body : ∃ next : ∀ i : States n X, X i.1.1 (i.1.2.val + 1),
      Binary (fun i ↦ .pair (src i.1.1) (.pair (.idx i.1.2.val) (enc i.1.1 i.1.2.val i.2)))
        (fun i ↦ enc i.1.1 (i.1.2.val + 1) (next i))) :
    ∃ out : ∀ u, X u (n u), Binary src (fun u ↦ enc u (n u) (out u)) := by
  obtain ⟨next,hn⟩ := body
  let w := TrimodularIP.RepresentativeCode.walk n X init next
  let s := fun u k ↦ if h : k ≤ n u then enc u k (w u k h) else Value.idx 0
  let f := fun i : Steps n ↦ (⟨i,w i.1 i.2.val i.2.isLt.le⟩ : States n X)
  have hf (i : Steps n) : s i.1 i.2.val = enc i.1 i.2.val (f i).2 :=
    dite_eq_left i.2.isLt.le
  refine ⟨fun u ↦ w u _ le_rfl,?_⟩
  suffices Binary src (fun u ↦ s u (n u)) from this.congr fun u ↦ dite_eq_left le_rfl
  refine Binary.loop (v := s) count (start.congr fun u ↦ ?_) ?_ ?_
  · simp [s,w,TrimodularIP.RepresentativeCode.walk]
  · exact (store.pull f).mono fun i ↦ by rw [hf]
  · have a := Binary.arg (fun i : Steps n ↦ src i.1)
      (fun i ↦ .pair (.idx i.2.val) (s i.1 i.2.val))
    have inp := a.fst.pair (a.snd.fst.pair (a.snd.snd.congr hf))
    refine (inp.seq (hn.pull f)).congr fun i ↦ ?_
    unfold s
    rw [dite_eq_left (show i.2.val + 1 ≤ n i.1 from i.2.isLt)]
    rfl

end GroupOptimization.GeneralDeltaIP.Gain

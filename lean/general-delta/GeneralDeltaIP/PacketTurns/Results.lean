import GeneralDeltaChallenges.PacketTurns
import GeneralDeltaIP.BorderArcs.Results
import GeneralDeltaIP.PacketSample.Results

/-! # Alternating flips contradict the acyclic order of repeated blocks -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Border Track Finset

theorem direction : Direction := by
  intro R C S T I J t A B p q size same i j b flip
  let x : Fin t := ⟨0,by omega⟩
  let y : Fin t := ⟨1,by omega⟩
  have lt : x < y := by exact Nat.zero_lt_one
  have read (u v : Fin t) : A.entry (p u i) (q v j) =
      if u < v then B.upper i j else if v < u then B.lower i j else B.middle.entry i j :=
    congrArg (fun Z ↦ Z.entry (u,i) (v,j)) same
  have bit : ∀ a d : ZMod 2, a ≠ d → d + a = 1 := by decide
  cases b
  · have ne := flip y x lt
    rw [read,read,ite_eq_right lt.not_gt,ite_eq_left lt,ite_eq_right (lt_irrefl x),
      ite_eq_right (lt_irrefl x)] at ne
    exact bit _ _ ne
  have ne := flip x y lt
  rw [read,read,ite_eq_left lt,ite_eq_right (lt_irrefl y),ite_eq_right (lt_irrefl y)] at ne
  exact bit _ _ ne

private theorem restrict_flips {R C S T : Type} {n t : ℕ} {A : Chart R C S T}
    {p : Fin n → R} {q : Fin n → C} {b : Bool} (e : Fin t ↪o Fin n)
    (flip : flips A p q b) : flips A (p ∘ e) (q ∘ e) b := by
  intro i j lt
  exact flip (e i) (e j) (by simpa using lt)

theorem noTurns : NoTurns := by
  intro I _ _ h
  let t := 3 + 2 * Fintype.card I
  obtain ⟨n,extract⟩ := sample (I := I) (J := I) h 1 t (by unfold t; omega)
  refine ⟨n,?_⟩
  intro R C S T _ _ hs ht A p q f b validA cp cq cycle
  obtain ⟨e,B,recurs,good,_⟩ := extract hs ht (by decide : Fintype.card Unit ≤ 1)
    le_rfl A p q (fun _ _ ↦ ()) validA cp cq
  obtain ⟨ord,_,up,down⟩ := acyclic B t (by unfold t; omega) good
  have arc (i : I) := direction A B _ _ (by unfold t; omega) recurs i i b
    (restrict_flips e (cycle i).1)
  have back (i : I) := direction A B _ _ (by unfold t; omega) recurs (f i) i (!b)
    (restrict_flips e (cycle i).2)
  cases b
  · obtain ⟨i,_,low⟩ := univ.exists_min_image (fun i : I ↦ ord (.inl i)) univ_nonempty
    exact (low (f i) (mem_univ _)).not_gt ((up _ _ (back i)).trans (down _ _ (arc i)))
  obtain ⟨i,_,high⟩ := univ.exists_max_image (fun i : I ↦ ord (.inl i)) univ_nonempty
  exact (high (f i) (mem_univ _)).not_gt ((up _ _ (arc i)).trans (down _ _ (back i)))

end GroupOptimization.GeneralDeltaIP.Packet

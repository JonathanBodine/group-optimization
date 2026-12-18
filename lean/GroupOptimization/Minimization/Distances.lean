import GroupOptimization.Minimization.GreedyPrograms

/-!
# Distances in the union of active orders

One sweep constructs the next reachable layer. The sentinel n is never admitted to
the first n layers. Counting the missed layers yields the exact SchrijverSFM distance.
-/

namespace GroupOptimization.GroupSFM

open SchrijverSFM Machine Schrijver
open private distance_le_n distance_pred distance_le_step distance_zero_iff
  from GroupOptimization.Algorithms.SubmodularMin
open scoped Classical

namespace Schrijver

noncomputable def layer {n : ℕ} (f : ValueFunction n) (w : Mixture n) (i : ℕ) :=
  Finset.univ.filter fun v ↦ distance f w v < i

theorem layer_step {n i : ℕ} (f : ValueFunction n) (w : Mixture n)
    (hi : i < n) (v : Fin n) :
    v ∈ layer f w (i+1) ↔ 0 < point f w v ∨ ∃ u ∈ layer f w i, Arc w u v := by
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, ← distance_zero_iff]
  constructor
  · intro h
    by_cases hz : distance f w v = 0
    · exact .inl hz
    have he : distance f w v = (distance f w v - 1) + 1 := by omega
    obtain ⟨u, ha, hu⟩ := distance_pred he (by omega)
    exact .inr ⟨u, by omega, ha⟩
  · rintro (h | ⟨u, h, ha⟩)
    · omega
    have := distance_le_step (f := f) ha
    omega

theorem missed_layers {n : ℕ} (f : ValueFunction n) (w : Mixture n) (v : Fin n) :
    (∑ i : Fin n, if v ∉ layer f w (i.val + 1) then 1 else 0) = distance f w v := by
  let d := distance f w v
  have hd : d ≤ n := distance_le_n ..
  let j : Fin d ↪ Fin n := ⟨Fin.castLE hd, fun _ _ h ↦ Fin.ext (congrArg (@Fin.val n) h)⟩
  have he : (Finset.univ.filter fun i : Fin n ↦ v ∉ layer f w (i.val+1)) =
      Finset.univ.map j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, layer, Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨i.val, by dsimp [d]; omega⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      change ¬ d < k.val + 1
      omega
  rw [Finset.sum_boole, he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact Nat.cast_id _

end Schrijver

namespace Machine.Run

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
variable {P : ∀ u, State (n u)} {f : ∀ u, ValueFunction (n u)}
variable {i j : ∀ u, Fin (n u)}

theorem arc (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (Arc (P u).mix (i u) (j u)))) := by
  refine (hp.snd.len.any
    (R := fun u a ↦ (P u).wt a ≠ 0 ∧ (P u).ord a (i u) < (P u).ord a (j u))
    ?_).iff fun u ↦ ((hv u).arc _ _).symm
  intro D l ha
  have ho := (hp.pull l).orderAt ha
  have hpos := (((hp.pull l).weightAt ha).eqQ (.zeroQ D)).neg
  exact hpos.conj (((ho.rank (hi.pull l)).lt (ho.rank (hj.pull l))).iff fun _ ↦ Iff.rfl)

theorem reach (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix)))
    (hk : SP E (fun u ↦ .idx (k u))) (hn : ∀ u, k u ≤ n u) :
    SP E (fun u ↦ .mask (layer (f u) (P u).mix (k u))) := by
  let s := fun u j ↦ Value.mask (layer (f u) (P u).mix j)
  have hs : Storage E k s (fun _ _ _ ↦ True) := .masks hx.len.idx_time
  refine hk.fold ?_ hs fun D l hi h ↦ ?_
  · exact hx.len.empty.congr fun _ ↦ by simp [s, layer]
  · refine (hx.len.pull l).mask fun F r hj ↦ ?_
    have hpos := (zeroQ F).ltQ ((hx.pull (r.trans l)).entry hj)
    have hn' := (hx.len.pull (r.trans l))
    have hr := hn'.any
      (R := fun (z : Steps fun i : Steps k ↦ n i.1) v ↦ v ∈ layer (f z.1.1) (P z.1.1).mix z.1.2.val ∧
        Arc (P z.1.1).mix v z.2) ?_
    · exact (hpos.disj hr).iff fun z ↦
        (layer_step _ _ (z.1.2.isLt.trans_le (hn _)) z.2).symm
    · intro H t hu
      have ha := hp.pull (t.trans (r.trans l))
      exact ((h.pull (t.trans r)).mem hu).conj (ha.arc (fun z ↦ hv z.1.1.1) hu (hj.pull t))

theorem distances (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix))) :
    SP E (fun u ↦ .vec (n u) fun v ↦ .idx (distance (f u) (P u).mix v)) := by
  refine hx.len.vec fun D l hvtx ↦ ?_
  refine ((hx.len.pull l).sumIdx (x := fun z a ↦
    if z.2 ∉ layer (f z.1) (P z.1).mix (a.val + 1) then 1 else 0)
    ?_).congr fun i ↦ by rw [missed_layers]
  intro F r ha
  have hs := (hp.pull (r.trans l)).reach (fun z ↦ hv z.1.1) (hx.pull (r.trans l))
    (ha.add (.one F)) fun z ↦ z.2.isLt
  exact (hs.mem (hvtx.pull r)).neg.iteIdx (.one F) (.zero F)

theorem unreachableSet (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix))) :
    SP E (fun u ↦ .mask (unreachable (f u) (P u).mix)) := by
  have hd := hp.distances hv hx
  refine hx.len.mask fun D l hi ↦ ?_
  exact (((hd.pull l).get (i := fun i ↦ i.2) hi).eq (hx.len.pull l)).iff
    fun _ ↦ by simp [unreachable]

theorem terminal (hp : SP E (fun u ↦ .pack (P u))) (hv : ∀ u, (P u).Valid)
    (hx : SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix))) :
    SP E (fun u ↦ .bit (decide (Terminal (f u) (P u).mix))) := by
  have hu := hp.unreachableSet hv hx
  have h := hx.len.all (R := fun u v ↦ SchrijverSFM.point (f u) (P u).mix v < 0 →
    v ∈ unreachable (f u) (P u).mix)
    fun D l hi ↦ (((hx.pull l).entry hi).ltQ (.zeroQ D)).imp ((hu.pull l).mem hi)
  exact h.iff fun _ ↦ Iff.rfl

end Machine.Run

end GroupOptimization.GroupSFM

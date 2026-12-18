import GroupOptimization.Minimization.BackwardProgram
import GroupOptimization.Minimization.PivotProgram
import GroupOptimization.Minimization.ExchangeBounds

/-!
# Programs for the exchange step

The branch test scans the entire interval. In the positive case, every vector
coordinate is recovered by the certified reverse-rank solve, before division
by the strictly positive sum of those coordinates.
-/

namespace GroupOptimization.GroupSFM

open Schrijver SchrijverSFM RationalTape
open scoped Classical Matrix

noncomputable def Schrijver.movedTable {n : ℕ} (f : ValueFunction n) (o : Order n)
    (s : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun v ↦ greedy f (move o s v)

namespace Machine

def Value.splitMass {n} (e : Exchange n) := pair (.rats e.share) (.rat e.delta)

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ} {R : Ω → ℕ → ℕ}
variable {o : ∀ u, Order (n u)} {f : ∀ u, ValueFunction (n u)}
variable {s t v : ∀ u, Fin (n u)}

theorem Run.move (ho : SP E (fun u ↦ .order (o u))) (hs : SP E (fun u ↦ .idx (s u).val))
    (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .order (Schrijver.move (o u) (s u) (v u))) := by
  have a := ho.rank hs
  have b := ho.rank hv
  have h := (a.lt b).iff (B := fun u ↦ o u (s u) < o u (v u)) fun _ ↦ Iff.rfl
  refine h.branchOn ?_ ?_
  · intro D l
    refine (ho.len.pull l).vec fun F k hi ↦ ?_
    have p := k.trans l
    have r := (ho.pull p).rank hi
    have hr := ((a.pull p).le r).conj (r.lt (b.pull p))
    have y := hr.iteIdx (r.add (.one F)) r
    refine ((hi.eqFin (hv.pull p)).iteIdx (a.pull p) y).congr fun i ↦ ?_
    rw [moved i.1.2 i.2]
    rfl
  · intro D l
    exact (ho.pull l).congr fun i ↦ by rw [Schrijver.move, dite_eq_right i.2]

theorem Evaluates.moved (ev : Evaluates E f R) (ho : SP E (fun u ↦ .order (o u)))
    (hs : SP E (fun u ↦ .idx (s u).val)) :
    Run E (fun u ↦ .mat (movedTable (f u) (o u) (s u)))
      (fun u B ↦ ∀ v i, ratSize (greedy (f u) (move (o u) (s u) v) i) ≤ greedySize (R u B)) :=
  ho.len.tab (post := fun u v B ↦
    ∀ i, ratSize (greedy (f u) (move (o u) (s u) v) i) ≤ greedySize (R u B))
    fun _ l hi ↦ (ev.pull l).greedyColumn ((ho.pull l).move (hs.pull l) hi)

namespace Run

theorem changesTable (ha : SP E (fun u ↦ .rats (greedy (f u) (o u))))
    (hm : SP E (fun u ↦ .mat (movedTable (f u) (o u) (s u)))) :
    SP E (fun u ↦ .mat (changes (f u) (o u) (s u))) := by
  refine ha.len.vec fun _ l hi ↦ (ha.len.pull l).vector fun _ k hj ↦ ?_
  exact ((((hm.pull l).line hi).pull k).entry hj).subQ ((ha.pull (k.trans l)).entry hj)

private theorem vanishing_test (hi : SP E (fun u ↦ .mask (interval (o u) (s u) (t u))))
    (hc : SP E (fun u ↦ .mat (changes (f u) (o u) (s u))))
    (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .bit (decide (v u ∈ interval (o u) (s u) (t u) ∧
      changes (f u) (o u) (s u) (v u) (v u) = 0))) :=
  (hi.mem hv).conj (((hc.line hv).entry hv).eqQ (.zeroQ E))

theorem splitMass (ho : SP E (fun u ↦ .order (o u))) (hs : SP E (fun u ↦ .idx (s u).val))
    (ht : SP E (fun u ↦ .idx (t u).val))
    (hc : SP E (fun u ↦ .mat (changes (f u) (o u) (s u))))
    (hf : ∀ u, Submodular (f u)) (hst : ∀ u, o u (s u) < o u (t u)) :
    SP E (fun u ↦ .splitMass (exchange (hf u) (o u) (s u) (t u))) := by
  have hi := ho.intervalMask hs ht
  let test := fun u v ↦ v ∈ interval (o u) (s u) (t u) ∧ changes (f u) (o u) (s u) v v = 0
  have hv := ho.len.any (R := test) fun _ l hj ↦
    (hi.pull l).vanishing_test (hc.pull l) hj
  refine hv.branchOn ?_ ?_
  · intro D l
    have hj := (ho.len.pull l).selectIndex (R := fun u ↦ test u.1) (fun u ↦ u.2)
      fun _ k hj ↦ (hi.pull (k.trans l)).vanishing_test (hc.pull (k.trans l)) hj
    have ha := (ho.len.pull l).vector
      (x := fun u w ↦ if w = pick u.2 then (1 : ℚ) else 0)
      fun F k hw ↦ (hw.eqFin (hj.pull k)).iteQ (.oneQ F) (.zeroQ F)
    exact (ha.both (.zeroQ D)).congr fun u ↦ by
      rw [exchange, dite_eq_left (show Vanishes (f u.1) (o u.1) (s u.1) (t u.1) from u.2)]
      rfl
  · intro D l
    have hx := (ho.pull l).backwards (hi.pull l) (ht.pull l) (hc.pull l)
      fun u ↦ coefficients_system (hf u.1) u.2
    refine hx.share fun F k hx' _ ↦ ?_
    have hsum := hx'.len.sumQ (x := fun u ↦ coefficients (hf u.1) u.2)
      fun _ r hw ↦ (hx'.pull r).entry hw
    have hd := hsum.invQ fun u ↦ (coefficients_pos (hf u.1) (hst u.1) u.2).ne'
    have ha := hx'.len.vector
      (x := fun u w ↦ (∑ v, coefficients (hf u.1) u.2 v)⁻¹ * coefficients (hf u.1) u.2 w)
      fun _ r hw ↦ (hd.pull r).mulQ ((hx'.pull r).entry hw)
    exact (ha.both hd).congr fun u ↦ by
      rw [exchange, dite_eq_right (show ¬ Vanishes (f u.1) (o u.1) (s u.1) (t u.1) from u.2)]
      rfl

end Run

end Machine

end GroupOptimization.GroupSFM

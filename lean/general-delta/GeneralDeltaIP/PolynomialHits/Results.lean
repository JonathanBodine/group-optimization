import GeneralDeltaIP.PolynomialHits.Return
import Mathlib.Algebra.Group.TransferInstance

/-! # A single pin budget for every labelling of bounded order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

private theorem hit_of_return (H : Type) [AddCommGroup H] [Fintype H] (d : ℕ) :
    ∃ t : ℕ, HitAt H d t := by
  obtain ⟨n,hr⟩ := returnAll H d
  refine ⟨n, ?_⟩
  intro V _ _ L F f h hf hh
  have hn : ¬ Large L F n := by
    intro hl
    obtain ⟨X,hx,hp,he⟩ := hr h hf hl
    exact hp.not_ge (hh _ hx he)
  unfold Large at hn
  push Not at hn
  obtain ⟨P,hP,hit⟩ := hn
  exact ⟨P,hP.le,hit⟩

private theorem move_hit {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {d t t' : ℕ} (iso : G ≃+ H) (ht : HitAt H d t) (hle : t ≤ t') : HitAt G d t' := by
  intro V _ _ L F f hr hf hp
  obtain ⟨P,hP,hit⟩ := ht hr (hf.map iso.toAddMonoidHom)
    (fun X hx he => hp X hx (iso.injective he))
  exact ⟨P,hP.trans hle,hit⟩

theorem polynomialHits : PolynomialHits := by
  intro g d
  let law (m : ℕ) : Finite (AddCommGroup (Fin m)) := Finite.of_injective
    (fun H : AddCommGroup (Fin m) => H.toAdd.add) (fun _ _ h => AddCommGroup.ext h)
  let Family := Σ m : Fin (g+1), AddCommGroup (Fin m.val)
  choose t hit using fun M : Family => @hit_of_return (Fin M.1.val) M.2 _ d
  obtain ⟨b,hb⟩ := Finite.exists_le t
  refine ⟨b,?_⟩
  intro G _ _ hg
  let e := (Fintype.equivFin G).symm
  let M : Family := ⟨⟨Fintype.card G, Nat.lt_succ_of_le hg⟩,e.addCommGroup⟩
  exact @move_hit G (Fin M.1.val) _ M.2 d (t M) b (@AddEquiv.symm _ _ e.add (inferInstance : Add G) e.addEquiv) (hit M) (hb M)

end GroupOptimization.GeneralDeltaIP.PolyHit

import GeneralDeltaIP.AstraHost.Code

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Computing the relative sign of the interface -/

open findingSeparation_aux_search

namespace Code

universe w
variable {Ω : Type w} {E : Env Ω} {p n k : Ω → ℕ}
    {D : ∀ u, Mat ℤ (p u) (n u)}

theorem colorFixed {r : ℕ} {U : ∀ u, Mat ℤ (p u) r}
    (hn : SP E (fun u ↦ .idx (n u)))
    (hd : SP E (fun u ↦ .mat (overQ (D u)))) (hu : SP E (fun u ↦ .mat (overQ (U u)))) :
    SP E (fun u ↦ .bit (relative (preferred (D u) (U u)))) := by
  let pair (t : Ω → Choice) (u : Ω) := Value.pair (.bit (relative (t u)))
    (.mat (overQ (fresh (U u) (t u))))
  have next {a b : Ω → Choice}
      (x : SP E (pair a)) (y : SP E (pair b)) :
      SP E (pair (fun u ↦ better (D u) (U u) (a u) (b u))) := by
    have l : SP E (fun u ↦ .rat (mass (findingSeparation_aux_search.append (D u)
        (fresh (U u) (a u))))) :=
      (hd.representingSeparation_aux_appendColumnsZ x.snd).representingSeparation_aux_massProgram
        (hn.add (Run.const E (arity r)))
    have z : SP E (fun u ↦ .rat (mass (findingSeparation_aux_search.append (D u)
        (fresh (U u) (b u))))) :=
      (hd.representingSeparation_aux_appendColumnsZ y.snd).representingSeparation_aux_massProgram
        (hn.add (Run.const E (arity r)))
    refine ((l.leQ z).ite x y).congr fun u ↦ ?_
    simp only [pair,better,Int.cast_le]
    split <;> rfl
  have leaf (t : Choice) : SP E (pair (fun _ ↦ t)) :=
    (bit E _).both (hu.representingSeparation_aux_interfaceColumns t)
  exact (next (next (leaf (false,false)) (leaf (false,true)))
    (next (leaf (true,false)) (leaf (true,true)))).fst

theorem color {U : ∀ u, Mat ℤ (p u) (k u)}
    (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u)))
    (hd : SP E (fun u ↦ .mat (overQ (D u)))) (hu : SP E (fun u ↦ .mat (overQ (U u))))
    (small : ∀ u, k u ≤ 2) : SP E (fun u ↦ .bit (relative (preferred (D u) (U u)))) := by
  refine cases3 hk small ?_
  intro Ω' F f l j _ he
  let V : ∀ t, Mat ℤ (p (f t)) j := fun t ↦ he t ▸ U (f t)
  have v : SP F (fun t ↦ .mat (overQ (V t))) := by
    refine (hu.pull l).congr fun t ↦ ?_
    dsimp [V]
    generalize_proofs
    cases he t
    rfl
  refine (colorFixed (hn.pull l) (hd.pull l) v).congr fun t ↦ ?_
  dsimp [V]
  generalize_proofs
  cases he t
  rfl

theorem triangle {t : Ω → Bool} (hk : SP E (fun u ↦ .idx (k u))) (small : ∀ u, k u ≤ 2)
    (ht : SP E (fun u ↦ .bit (t u))) : SP E (fun u ↦ .mat (overQ (tri (t u) (k u)))) := by
  refine cases3 hk small ?_
  intro Ω' F f l j _ he
  have lit (b) : SP F (fun _ ↦ .mat (overQ (tri b j))) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.literalInt F _
  refine ((ht.pull l).holds.ite (lit true) (lit false)).congr fun u ↦ ?_
  rw [he u]
  cases t (f u) <;> rfl

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host

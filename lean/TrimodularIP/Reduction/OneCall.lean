import TrimodularIP.Reduction.Query

/-!
# The mathematical one-call reduction in Proposition 2.3

The execution proof for constructing and decoding this call is separate.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

/-- The mathematical output and input-size contract after Paper II's
rank reduction. Only the no-variable case can return an optimum directly.
The decoder is a fixed substitution and an optional improving ray. -/
def OneCall (I : TrimodularIP.Instance) : Prop :=
  I.MinCorrect .infeasible ∨ (I.n = 0 ∧ I.MinCorrect (.optimal 0)) ∨
  ∃ (r : ℕ) (X : UnitBox (Fin I.m ⊕ Fin r) (I.n+r)) (u : Vec ℤ (I.n+r))
    (U : Mat ℤ I.n I.n) (s : Vec ℤ I.n) (d : Option (Vec ℤ I.n)),
    SmallCall I.m I.n r X u ∧ IsUnit U.det ∧
    ∀ o, X.Optimum u o → I.MinCorrect (decode U s d o)

variable {I : TrimodularIP.Instance} {U : Mat ℤ I.n I.n}

theorem no_variables (I : TrimodularIP.Instance) (hn : I.n = 0) : OneCall I := by
  have he (x : Vec ℤ I.n) : x = 0 := by
    ext i
    have := i.isLt
    omega
  by_cases hb : 0 ≤ I.b
  · refine .inr (.inl ⟨hn,?_,fun x _ ↦ ?_⟩)
    · simpa only [mulVec_zero] using hb
    · rw [he x]
  · refine .inl (fun x hx ↦ hb ?_)
    change I.A *ᵥ x ≤ I.b at hx
    rwa [he x,mulVec_zero] at hx

theorem of_prepared (hn : 1 ≤ I.n) (hu : IsUnit U.det) (hf : Full (I.A * U))
    (hd : ∀ f, |orderedDet (I.A * U) f| ≤ 3) (hm : ∀ i j, |(I.A * U) i j| ≤ 3)
    (hb : HasBlock (I.A * U)) {out}
    (ho : Prepared (I.A * U) I.b (transformed U I.c) out) : OneCall I := by
  cases ho with
  | infeasible h => exact .inl (lift_empty hu h)
  | optimal _ v h =>
    obtain ⟨u,hs,hp,_⟩ := choose_cost (transformed U I.c)
    obtain ⟨r,p,hs',he⟩ := h.call hn hf hd hm hb hs hp
    refine .inr (.inr ⟨r,_,_,U,shift v.val,none,hs',hu,fun o hx ↦ ?_⟩)
    specialize he o hx
    cases o with
    | none => exact lift_empty hu he
    | some x => exact lift_optimum hu he
  | unbounded _ _ v z h hz hw =>
    obtain ⟨u,hs,hp,h₀⟩ := choose_cost (0 : Vec ℤ I.n)
    obtain rfl := h₀ rfl
    obtain ⟨r,p,hs',he⟩ := h.call hn hf hd hm hb hs hp
    refine .inr (.inr ⟨r,_,_,U,shift v.val,some z,hs',hu,fun o hx ↦ ?_⟩)
    specialize he o hx
    cases o with
    | none => exact lift_empty hu he
    | some x => exact lift_unbounded he.1 hz hw

theorem oneCall (I : TrimodularIP.Instance) (h : RankMinors I.A 3)
    (hr : (overQ I.A).rank = I.n) : OneCall I := by
  by_cases hn : I.n = 0
  · exact no_variables I hn
  obtain ⟨U,hU,hf,hd,he,hb⟩ := normalize_input h hr
  obtain ⟨q,d,e,hq⟩ := preprocess
  obtain ⟨_,_,_,_,_,_,ho⟩ := hq (I.A * U) I.b (transformed U I.c) hf hd
  exact of_prepared (by omega) hU hf hd he hb ho

end GroupOptimization.TrimodularIP.Short

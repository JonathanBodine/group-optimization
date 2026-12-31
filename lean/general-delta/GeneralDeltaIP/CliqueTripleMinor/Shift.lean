import GeneralDeltaChallenges.CliqueForest

/-! # The scalar discrepancy after shifting the forest gains -/

namespace GroupOptimization.GeneralDeltaIP.Clique.TripleMinor

open Relations Finset

variable {I M : Type} {k n : ℕ} {a b : I → M} {J F : Set I}
    {d : Bits I} {C : Node n → Set M} {q : Link n → I} {p : Bits M}

theorem potentials (forest : Forest a b J F) (h : I → Bits (Fin k)) :
    ∃ θ : M → Bits (Fin k), ∀ e ∈ F, h e = θ (a e) + θ (b e) := by
  choose r hr using fun i ↦ forest.free (fun e ↦ h e i)
  exact ⟨fun x i ↦ r i x,fun e he ↦ funext fun i ↦ hr i e he⟩

/-- On the endpoints of a model link we may read any branch representatives.
The value of a sum of two potentials is independent of the link orientation. -/
theorem ends (shape : Shape a b C J q) (y : Bits M)
    (same : ∀ e ∈ J, y (a e) = y (b e)) (j : Link n)
    {x z : M} (hx : x ∈ C (src j)) (hz : z ∈ C (dst j)) :
    y (a (q j)) + y (b (q j)) = y x + y z := by
  have conn := shape.connected y same
  rcases shape.cross j with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [conn _ _ ha _ hx,conn _ _ hb _ hz]
  · rw [conn _ _ ha _ hz,conn _ _ hb _ hx,add_comm]

/-- If all three contracted matching gains agreed at one pair, their sum at the
chosen bit would also agree, contradicting the two distinct pattern flags. -/
theorem mismatch (pat : Pattern a b d C J q p) (forest : Forest a b J F)
    (h : Fin 3 → I → Bits (Fin k)) (β : Fin k)
    (sum : ∀ e, ∑ t, h t e β = d e) (θ : Fin 3 → M → Bits (Fin k))
    (fit : ∀ t, ∀ e ∈ F, h t e = θ t (a e) + θ t (b e)) (i : Fin n) :
    ∃ t, shifted a b q (h t) (θ t) (.inl (i,i)) ≠ shifted a b q (h t) (θ t) (.inr i) := by
  let r (x : M) := ∑ t, θ t x β
  let y (x : M) := r x + p x
  have same : ∀ e ∈ J, y (a e) = y (b e) := by
    apply forest.span
    intro e he
    have eq : r (a e) + r (b e) = p (a e) + p (b e) := by
      rw [← pat.zero e (forest.sub he),← sum e]
      simp only [r,← sum_add_distrib, fit _ e he,Pi.add_apply]
    exact (show ∀ a b c d : ZMod 2, a+b = c+d → a+c = b+d by decide) _ _ _ _ eq
  have value (j : Link n) :
      (∑ t, shifted a b q (h t) (θ t) j β) =
        flag j + (y (a (q j)) + y (b (q j))) := by
    simp only [shifted,Pi.add_apply,sum_add_distrib,sum,← pat.values j]
    exact (show ∀ a b c d e : ZMod 2,
      a + b + c = a + d + e + (b + d + (c + e)) by decide) _ (r _) (r _) _ _
  obtain ⟨x,hx⟩ := pat.active (i,false)
  obtain ⟨z,hz⟩ := pat.active (i,true)
  by_contra! equal
  have eq := Finset.sum_congr (s₁ := univ) rfl (fun t _ ↦ congrFun (equal t) β)
  rw [value,value,ends pat.toShape y same (.inl (i,i)) hx hz,
    ends pat.toShape y same (.inr i) hx hz] at eq
  exact zero_ne_one (add_right_cancel eq)

end GroupOptimization.GeneralDeltaIP.Clique.TripleMinor

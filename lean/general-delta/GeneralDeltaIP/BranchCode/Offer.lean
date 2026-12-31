import GeneralDeltaIP.BranchCode.Basic

/-! # Selecting a word from many branches

A spurious right side can produce a word even when its intended branch
is empty. Only a word satisfying the original problem may be offered.
For every nonempty branch the offered word is at least as good as all
words on that branch. These two properties suffice for global optimality.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP

def Offer (D : Panel) (I : Box D.J.n) (c : Fin D.J.n → ℤ) (v : Fin D.j → ℤ)
    (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, D.feasible I x ∧ D.P *ᵥ x = v) ∨
  ∃ x, out = withResult (.integerVector x) ∧ D.feasible I x ∧
    ∀ y, D.feasible I y → D.P *ᵥ y = v → c ⬝ᵥ x ≤ c ⬝ᵥ y

variable {D : Panel} {k L : ℕ} {I : Box D.J.n} {c : Fin D.J.n → ℤ}
  {v : Fin D.j → ℤ} {out : Value}

theorem Offer.candidate (h : D.Offer I c v out) : Candidate (n := D.J.n) out := by
  rcases h with h|⟨x,he,_⟩
  · exact .inl h.1
  exact .inr ⟨x,he⟩

theorem Offer.attained (h : D.Offer I c v out) {x} (hx : D.feasible I x)
    (he : D.P *ᵥ x = v) :
    ∃ y, out = withResult (.integerVector y) ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x := by
  rcases h with h|⟨y,hy,_,best⟩
  · exact (h.2 ⟨x,hx,he⟩).elim
  exact ⟨y,hy,best _ hx he⟩

theorem Offer.sound {x} (h : D.Offer I c v (withResult (.integerVector x))) :
    D.feasible I x := by
  rcases h with ⟨h,_⟩|⟨y,hy,hf,_⟩
  · cases h
  have eq := (Value.pair.inj hy).2
  have e := eq_of_heq (Value.vec.inj eq).2
  have he : x = y := funext fun j ↦ Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun e j))
  exact he.symm ▸ hf

theorem combine {l : ℕ} {vs : Fin l → Fin D.j → ℤ} {offers : Fin l → Value}
    (h : D.Valid k L)
    (cover : ∀ y : Fin D.j → ℤ, (∀ a, |y a| ≤ ((D.J.n * L : ℕ) : ℤ)) → ∃ i, vs i = y)
    (valid : ∀ i, D.Offer I c (vs i) (offers i)) (best : Best c offers out) :
    D.optimal I c out := by
  rcases best with ⟨he,empty⟩|⟨x,i,he,hi,hb⟩
  · refine .inl ⟨he,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨j,hj⟩ := cover _ (h.cover hy)
    obtain ⟨z,hz,_⟩ := (valid j).attained hy hj.symm
    cases (empty j).symm.trans hz
  · have hx : D.feasible I x := Offer.sound ((hi.trans he) ▸ valid i)
    refine .inr ⟨x,he,hx,fun y hy ↦ ?_⟩
    obtain ⟨j,hj⟩ := cover _ (h.cover hy)
    obtain ⟨z,hz,hle⟩ := (valid j).attained hy hj.symm
    exact (hb j z hz).trans hle

end GroupOptimization.GeneralDeltaIP.Gain.Panel

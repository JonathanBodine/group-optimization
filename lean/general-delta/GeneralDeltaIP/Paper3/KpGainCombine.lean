import GeneralDeltaIP.Paper3.KpGainAssign

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable {W U : Set (M ⊕ C)} {φ : Coord k} {σ : Bits (M ⊕ C)} {w : C → Bits M}

/-- There is a balanced closed region between the prescribed roots and
the footprint. Path closure is independent of the assigned labels. -/
def Can (T : C → Set M) (W U : Set (M ⊕ C)) (G : Net (M ⊕ C)) :=
  ∃ B, U ⊆ B ∧ B ⊆ W ∧ Closed (stars T) W B ∧ ∃ q, Balanced G B q

def offset (φ : Coord k) (p : M ⊕ C → Word k) (z : Bits C) : Bits (M ⊕ C) :=
  Sum.elim (fun x ↦ φ (p (.inl x))) (fun i ↦ φ (p (.inr i)) + z i)

theorem b_shift {G : Net (M ⊕ C)} {A : Set (M ⊕ C)} {q : Bits (M ⊕ C)}
    (bal : Balanced G A q) (σ : Bits (M ⊕ C)) : Balanced (G.shift σ) A (σ + q) := by
  intro x hx y hy a e
  have eq := bal _ hx _ hy (σ x + a + σ y) e
  exact (by decide : ∀ s t b u v : ZMod 2, s + b + t = u + v → b = (s + u) + (t + v))
    _ _ a _ _ eq

theorem fixed_bal {A : Set (M ⊕ C)} {q : Bits (M ⊕ C)}
    (eq : ∀ i, Sum.inr i ∈ A → ∀ x ∈ T i, Sum.inl x ∈ A → w i x = q (.inr i) + q (.inl x)) :
    Balanced (fixed T w) A q := by
  rintro (x|i) hx (y|j) hy a e
  · exact False.elim e
  · exact e.2.trans ((eq _ hy _ e.1 hx).trans (add_comm _ _))
  · exact e.2.trans (eq _ hx _ e.1 hy)
  · exact False.elim e

theorem scalar_eq {A : Set (M ⊕ C)} {q : Bits (M ⊕ C)}
    (bal : Balanced (scalar T h p φ) A q)
    (i) (hi : Sum.inr i ∈ A) (x) (hx : x ∈ T i) (ha : Sum.inl x ∈ A) :
    φ (h i x) = (φ ∘ p + q) (.inr i) + (φ ∘ p + q) (.inl x) := by
  have eq := bal _ hi _ ha _ ⟨hx,rfl⟩
  simp only [map_add] at eq
  exact (by decide : ∀ a b c d e : ZMod 2, a + b + c = d + e →
    a = (b + d) + (c + e)) _ _ _ _ _ eq

theorem combine {u v t : C → M → Word k} {z : Bits C}
    (eq : ∀ i, ∀ x ∈ T i, w i x = φ (u i x + v i x + t i x) + z i)
    (ca : Can T W U (scalar T u p φ)) (cb : Can T W U (scalar T v p φ))
    (cc : Can T W U (scalar T t p φ)) : Can T W U ((fixed T w).shift σ) := by
  obtain ⟨A,ua,aw,cla,qa,ba⟩ := ca
  obtain ⟨B,ub,_,clb,qb,bb⟩ := cb
  obtain ⟨C',uc,_,clc,qc,bc⟩ := cc
  let q := (φ ∘ p + qa) + (φ ∘ p + qb) + (φ ∘ p + qc) + Sum.elim (fun _ ↦ 0) z
  refine ⟨A ∩ B ∩ C',fun _ h ↦ ⟨⟨ua h,ub h⟩,uc h⟩,fun _ h ↦ aw h.1.1,?_,σ+q,
    b_shift (fixed_bal ?_) σ⟩
  · rintro x ⟨⟨xa,xb⟩,xc⟩ y ⟨⟨ya,yb⟩,yc⟩ a S path sub _ h
    exact ⟨⟨cla _ xa _ ya _ _ path sub h,clb _ xb _ yb _ _ path sub h⟩,
      clc _ xc _ yc _ _ path sub h⟩
  rintro i ⟨⟨ia,ib⟩,ic⟩ x hx ⟨⟨xa,xb⟩,xc⟩
  rw [eq _ _ hx,map_add,map_add,scalar_eq ba _ ia _ hx xa,scalar_eq bb _ ib _ hx xb,
    scalar_eq bc _ ic _ hx xc]
  simp only [q,Pi.add_apply,Sum.elim_inr,Sum.elim_inl,add_zero]
  ac_rfl

theorem baseline (T : C → Set M) (h : C → M → Word k) (p : M ⊕ C → Word k)
    (φ : Coord k) (z : Bits C) :
    (net T h p 0).Sub ((fixed T (fun i x ↦ φ (h i x) + z i)).shift (offset φ p z)) := by
  have eq (i x) (zero : h i x + p (.inr i) + p (.inl x) = 0) :
      φ (h i x) + z i = offset φ p z (.inr i) + 0 + offset φ p z (.inl x) := by
    have e := congrArg φ zero
    simp only [map_zero,map_add] at e
    exact (by decide : ∀ a b c d : ZMod 2, a+b+c = 0 → a+d = b+d+0+c) _ _ _ _ e
  rintro (x|i) (y|j) b e
  · exact False.elim e
  · refine ⟨e.1,?_⟩
    rw [e.2.1,show ∀ u v : ZMod 2, u + 0 + v = v + 0 + u by decide]
    exact (eq _ _ e.2.2).symm
  · refine ⟨e.1,?_⟩
    rw [e.2.1]
    exact (eq _ _ e.2.2).symm
  · exact False.elim e

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

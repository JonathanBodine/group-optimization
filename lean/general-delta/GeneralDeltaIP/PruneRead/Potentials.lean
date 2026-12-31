import GeneralDeltaIP.PruneRead.Basic

/-! # The selected segments record differences at the sampled vertices -/

namespace GroupOptimization.GeneralDeltaIP.Prune.LineRead

open Binary Grid Relations Function
open scoped Classical

variable {n m : ℕ} {r s : Fin (m+1) ↪o Fin (n+1)}
    {a b : Fin m → Fin n} {p q : Fin (n+1) → Fin (m+1)}

theorem align (hr : Axis r a p) (hs : Axis s b q) (u : Bits (Vertex n))
    (zero : ∀ e ∈ pins r s a b, difference n u e = 0) :
    difference n u ∘ edge r s a b = difference m (u ∘ vertex r s) := by
  funext e
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · have flat (k) (hk : k ∉ Set.range a) : u (k.castSucc,s j) = u (k.succ,s j) :=
      sub_eq_zero.mp (zero (.inl (k,s j)) ⟨⟨j,rfl⟩,hk⟩)
    obtain ⟨l,h⟩ := hr.force (fun v ↦ u (v,s j)) flat i
    exact congrArg₂ (· - ·) l h
  have flat (k) (hk : k ∉ Set.range b) : u (r i,k.castSucc) = u (r i,k.succ) :=
    sub_eq_zero.mp (zero (.inr (r i,k)) ⟨⟨i,rfl⟩,hk⟩)
  obtain ⟨l,h⟩ := hs.force (fun v ↦ u (r i,v)) flat j
  exact congrArg₂ (· - ·) l h

/-- Extend a potential as a constant on every interval contracted by
the axis maps, preserving all sampled values. -/
theorem lift (hr : Axis r a p) (hs : Axis s b q) (z : Bits (Vertex m)) :
    ∃ u : Bits (Vertex n), (∀ e ∈ pins r s a b, difference n u e = 0) ∧
      u ∘ vertex r s = z := by
  refine ⟨fun v ↦ z (p v.1,q v.2),?_,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩) h
    · exact sub_eq_zero.mpr (congrArg (fun x ↦ z (x,q j)) (hr.flat i h.2))
    exact sub_eq_zero.mpr (congrArg (fun x ↦ z (p i,x)) (hs.flat j h.2))
  funext v
  simp [vertex,hr.back,hs.back]

theorem grid (hr : Axis r a p) (hs : Axis s b q) :
    HasMinor (project (gradient n) (lines r s)) (gradient m) := by
  refine retained (edge_inj hr hs) sub inside off ?_
  ext y
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨_,(align hr hs u zero).symm⟩
  rintro ⟨z,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift hr hs z
  exact ⟨_,⟨u,rfl⟩,zero,align hr hs u zero⟩

end GroupOptimization.GeneralDeltaIP.Prune.LineRead

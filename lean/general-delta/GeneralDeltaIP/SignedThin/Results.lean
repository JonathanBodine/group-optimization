import GeneralDeltaIP.SignedThin.Basic

/-! # Thinning a doubled signed clique to a simple model -/

namespace GroupOptimization.GeneralDeltaIP.Signed

namespace Thinning

def index {n : ℕ} (z : (Fin n × Bool) × Bool) : Fin (n+n) × Bool :=
  (finSumFinEquiv (if z.2 then Sum.inr z.1.1 else Sum.inl z.1.1),z.1.2)

theorem injective {n : ℕ} : Function.Injective (index (n := n)) := by
  rintro ⟨⟨i,a⟩,s⟩ ⟨⟨j,b⟩,t⟩ h
  obtain ⟨eq,rfl⟩ := Prod.mk.inj h
  have same := finSumFinEquiv.injective eq
  cases s <;> cases t <;> simp_all [index]

end Thinning

theorem thinExtra : ThinExtra := by
  rintro V G n ⟨p,A,m,extra⟩
  let B := A ∘ Thinning.index
  have model : Model (G.shift p) B :=
    ⟨fun i ↦ m.active _,fun _ _ ne ↦ m.apart (Thinning.injective.ne ne),
      fun i ↦ m.tree _,fun i j ne ↦ m.link _ _ (Thinning.injective.ne ne)⟩
  refine ⟨p,Thinning.thin (G.shift p) B,Thinning.extend B,
    fun _ _ _ e ↦ e.1,Thinning.model model,?_,Thinning.room model,?_⟩
  · exact fun _ _ _ _ e f ↦ e.2.trans f.2.symm
  intro i
  exact Thinning.odd (by simp) (extra (finSumFinEquiv (Sum.inl i)))

end GroupOptimization.GeneralDeltaIP.Signed

import GeneralDeltaIP.FlowEquality.Fence
import GeneralDeltaIP.FlowEqualityGeometry.Wall
import GeneralDeltaIP.FlowEqualityGeometry.Rails

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}


private theorem dimensions (l t : ℕ) :
    ∃ r c : ℕ, 0 < r ∧ 0 < c ∧ Nonempty (Layout l t r c) := by
  let n := 400*l+1
  let w := l+1
  let a := l+1
  let b := a+l+1
  let d := b+(w+w+1)
  let e := d+l+1
  let z := e+l+1
  exact ⟨z+1,n+t*w,Nat.zero_lt_succ _,(by dsimp [n]; omega),
    ⟨⟨n,w,a,b,d,e,z,Nat.lt_succ_self _,Nat.lt_succ_self _,le_rfl,Nat.lt_succ_self _,
      Nat.lt_succ_self _,rfl,Nat.lt_succ_self _,Nat.lt_succ_self _,Nat.lt_succ_self _⟩⟩⟩

private theorem rack_size (h l t s₀ : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ s₀ < s ∧
      ∀ {V I G : Type} [Fintype V] [AddCommGroup G] [Fintype G]
        {f : I → Dart V} {γ : I → G} {R : Finset V} {wrap : Bool},
        Fintype.card G ≤ h → HubPersistent f R l → Picture f R l s wrap →
        ∃ M : Rack f γ R h l t, wrap → M.Wrap := by
  obtain ⟨r,c,rr,rc,⟨D⟩⟩ := dimensions l t
  let s := 2 + span h r c + s₀
  have hs : 2 ≤ s := by omega
  refine ⟨s,hs,by omega,?_⟩
  intro V I G _ _ _ f γ R wrap bound persist pic
  obtain ⟨B⟩ := deck γ hs pic
  obtain ⟨M⟩ := stage B bound (show span h r c ≤ s by omega) rr rc
  exact ⟨D.rack M persist h,D.wrapRack M persist h⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

theorem portGeometry : PortGeometry := by
  intro p h b
  let l₂ := 3*b
  obtain ⟨t₂,r₂⟩ := enough_exists b (colors h)
  obtain ⟨q,_,hq,make₂⟩ := rack_size h l₂ t₂ (2*l₂+1)
  obtain ⟨K,get⟩ := root hq
  let l₁ := 3*(b+2*K)
  obtain ⟨t₁,r₁⟩ := enough_exists (b+2*K) (colors h)
  obtain ⟨s,hs,_,make₁⟩ := rack_size h l₁ t₁ 0
  obtain ⟨d,board⟩ := Flow.hubFence p l₁ s hs
  refine ⟨d+l₁+l₂,?_⟩
  intro V I G _ _ _ _ f γ R H bound pack _ keep
  have reach : Stays f γ R H (d+l₁+l₂) := keep
  have persist {u} (hu : u ≤ d+l₁+l₂) : HubPersistent f R u := by
    intro X sz
    obtain ⟨T,hub,_⟩ := reach X (sz.trans hu)
    exact ⟨T,hub⟩
  change Goal f γ R H p h b
  by_contra neg
  have pic := picture hs (board f R pack (persist (by omega)))
  obtain ⟨M,_⟩ := make₁ (γ := γ) bound (persist (by omega)) pic
  have many := swarm M pack bound (reach.shrink (by omega)) r₁ le_rfl neg
  have wall := get (show l₂ ≤ l₁ by dsimp [l₁,l₂]; omega) many
  obtain ⟨N,wrapped⟩ := make₂ (γ := γ) bound (persist (by omega)) (wrappedPicture wall)
  exact neg (wrapGoal pack bound (reach.shrink (by omega)) r₂ le_rfl (wrapped rfl))

end GroupOptimization.GeneralDeltaIP.Flow.Equality

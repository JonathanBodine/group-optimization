import GeneralDeltaChallenges.AstraWalksLinkage
import GeneralDeltaIP.AstraWalks.Returns

/-! # Compressing physical vertices and passing to one excursion -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails.Tour
open GeneralDeltaIP.Flow Finset Relation
open scoped Classical

variable {V I : Type} {f : I → Dart V}
  {S : Finset I} {T : Tour f S} {L M : Tracks} {X : Finset ℕ}
  {D : Set ℕ} {i j z : ℕ}

def Hop (T : Tour f S) (M : Tracks) (D : Set ℕ) (i j : ℕ) :=
  i ∈ D ∧ j ∈ D ∧ Active M i ∧ Active M j ∧ (Step M i j ∨ T.Contact i j)

def Path (T : Tour f S) (M : Tracks) (D : Set ℕ) := ReflTransGen (T.Hop M D)

def Cross (T : Tour f S) (M : Tracks) (D : Set ℕ) (X : Finset ℕ) (z : ℕ) :=
  ∃ i ∈ X, ∃ j ∈ X, i < z ∧ z ≤ j ∧ i ∈ D ∧ j ∈ D ∧ T.Path M D i j

theorem Path.reverse (h : T.Path M D i j) : T.Path M D j i := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    refine ih.head ⟨e.2.1,e.1,e.2.2.2.1,e.2.2.1,?_⟩
    rcases e.2.2.2.2 with ⟨a,Y,b,u,v⟩|c
    · exact Or.inl ⟨a.symm,Y,b,v,u⟩
    exact Or.inr c.flip

theorem fromNet {W : Set (ℕ ⊕ V)} (x : X ∈ M)
    (p : TrackNet.joins (T.Net M) W (before V X z) (after V X z)) :
    T.Cross M (Sum.inl ⁻¹' W) X z := by
  obtain ⟨_,⟨i,hi,a,rfl⟩,_,⟨j,hj,b,rfl⟩,u,v,h⟩ := p
  let D := Sum.inl ⁻¹' W
  let Q : ℕ ⊕ V → Prop := Sum.elim
    (fun k ↦ T.Path M D i k ∧ Active M k)
    (fun w ↦ ∃ k ∈ D, T.Path M D i k ∧ Active M k ∧ (T.x k).1 = w)
  have step (l r) (e : TrackNet.link (T.Net M) W l r) (q : Q l) : Q r := by
    rcases e with ⟨l',r',e⟩
    cases l <;> cases r <;> simp only [Q,Sum.elim_inl,Sum.elim_inr,Net] at q e ⊢
    · obtain ⟨a,Y,m,h,k⟩ := e
      exact ⟨q.1.tail ⟨l',r',q.2,⟨Y,m,k⟩,Or.inl ⟨a,Y,m,h,k⟩⟩,⟨Y,m,k⟩⟩
    · exact ⟨_,l',q.1,q.2,e.2⟩
    · obtain ⟨k,l,p,m,c⟩ := q
      exact ⟨p.tail ⟨l,r',m,e.1,Or.inr (c.trans e.2.symm)⟩,e.1⟩
  have aux {w} (h : ReflTransGen (TrackNet.link (T.Net M) W) (.inl i) w) : Q w := by
    induction h with
    | refl => exact ⟨.refl,X,x,hi⟩
    | tail _ e ih => exact step _ _ e ih
  exact ⟨i,hi,j,hj,a,b,u,v,(show T.Path M D i j ∧ Active M j from aux h).1⟩

def Exit (T : Tour f S) (M : Tracks) (D : Set ℕ) (X : Finset ℕ) (z j : ℕ) :=
  ∃ a ∈ X, a < z ∧ a ∈ D ∧ ∃ i ∈ D, Active (M.erase X) i ∧ T.Contact a i ∧
    T.Path (M.erase X) D i j

def Excursion (T : Tour f S) (M : Tracks) (D : Set ℕ) (X : Finset ℕ) (z : ℕ) :=
  ∃ b ∈ X, z ≤ b ∧ b ∈ D ∧ ∃ j ∈ D, Active (M.erase X) j ∧ T.Contact b j ∧
    T.Exit M D X z j

theorem peel (o : T.Orderly L) (s : M ⊆ L) (x : X ∈ M)
    (p : T.Cross M D X z) (n : z ∉ D) : T.Excursion M D X z := by
  obtain ⟨i,u,j,v,a,b,h,_,p⟩ := p
  have cut {k} (m : Active M k) (d : k ∉ X) : Active (M.erase X) k := by
    obtain ⟨Y,w,t⟩ := m
    exact ⟨Y,mem_erase.mpr ⟨fun e ↦ d (e ▸ t),w⟩,t⟩
  have inX {k l} (e : Step M k l) (m : k ∈ X) : l ∈ X := by
    obtain ⟨_,Y,w,h,d⟩ := e
    exact o.layout.unique (s w) (s x) h m ▸ d
  by_contra bad
  have aux {k} (r : T.Path M D i k) :
      (k ∈ X ∧ k < z) ∨ (k ∉ X ∧ T.Exit M D X z k) := by
    induction r with
    | refl => exact Or.inl ⟨u,a⟩
    | @tail k l _ e ih =>
      obtain ⟨kd,ld,ka,la,e⟩ := e
      by_cases q : l ∈ X
      · left
        refine ⟨q,?_⟩
        rcases ih with ⟨w,t⟩|⟨w,t⟩
        · rcases e with e|e
          · have h := e.1
            have le : l ≠ z := fun h ↦ n (h ▸ ld)
            omega
          rwa [← o.simple X (s x) w q e]
        rcases e with ⟨d,Y,m,g,r⟩|c
        · exact (w (inX ⟨d.symm,Y,m,r,g⟩ q)).elim
        exact lt_of_not_ge fun le ↦ bad ⟨l,q,le,ld,k,kd,cut ka w,c.flip,t⟩
      right
      refine ⟨q,?_⟩
      rcases ih with ⟨w,t⟩|⟨w,r,y,c,yd,j,jd,ja,g,p⟩
      · exact ⟨k,w,t,kd,l,ld,cut la q,e.resolve_left fun d ↦ q (inX d w),.refl⟩
      refine ⟨r,y,c,yd,j,jd,ja,g,p.tail ⟨kd,ld,cut ka w,cut la q,?_⟩⟩
      rcases e with ⟨d,Y,m,g,r⟩|c
      · exact Or.inl ⟨d,Y,mem_erase.mpr ⟨fun e ↦ w (e ▸ g),m⟩,g,r⟩
      exact Or.inr c
  exact (aux p).elim (fun t ↦ b.not_gt t.2) (fun t ↦ t.1 v)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails.Tour

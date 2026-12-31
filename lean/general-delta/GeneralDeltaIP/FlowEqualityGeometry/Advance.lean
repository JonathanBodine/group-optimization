import GeneralDeltaIP.FlowEqualityGeometry.Select

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Rack

variable (M : Rack f γ R h l t)

def Advance (i : Fin t) (X : Finset V) (d e : Bool) : Prop :=
  ∀ j, j ∉ M.miss X → ∀ k, k ∉ M.miss X →
    Connect f (M.around i X) (M.pole j d) (M.pole k e)

def Move (i : Fin t) (X : Finset V) : Prop := ∀ d, ∃ e, M.Advance i X d e

variable {M} {i : Fin t} {d e : Bool}

theorem Advance.trans {z} (u : M.Advance i X d e) (v : M.Advance i X e z) :
    M.Advance i X d z := fun j hj k hk ↦ (u j hj j hj).trans (v j hj k hk)

theorem Move.loop (u : M.Move i X) (d : Bool) :
    ∃ e, M.Advance i X d e ∧ M.Advance i X e e := by
  obtain ⟨e,v⟩ := u d
  obtain ⟨z,w⟩ := u e
  by_cases same : e = d
  · subst e; exact ⟨_,v,v⟩
  by_cases eq : z = d
  · subst z; exact ⟨_,v,w.trans v⟩
  have : z = e := by cases z <;> cases d <;> cases e <;> simp_all
  subst z
  exact ⟨_,v,w⟩

end Rack

namespace Batch

variable {M : Rack f γ R h l t} (B : Batch M)

private theorem first (p : Trip f γ (↑(R \ B.Y)) Set.univ x y a) :
    ∃ v, (v = y ∨ ∃ j, ¬ B.free j v) ∧
      ∀ j, B.free j v → Connect f (M.around (B.idx j) (B.X j)) x v := by
  induction p with
  | nil hx => exact ⟨_,.inl rfl,fun j h ↦ .refl _ (B.usable h hx)⟩
  | @head x u v _ hx i _ e rest ih =>
    by_cases hit : ∃ j, ¬ B.free j x
    · exact ⟨x,.inr hit,fun j h ↦ .refl _ (B.usable h hx)⟩
    obtain ⟨z,caseZ,reach⟩ := ih
    push Not at hit
    refine ⟨z,caseZ,fun j h ↦ ?_⟩
    have t := reach j h
    exact ⟨B.usable (hit j) hx,t.2.head ⟨⟨_,e⟩,t.1⟩⟩

private theorem finish {j} {d : Bool} {k : Fin M.n} (hk : k ∉ M.miss B.Y)
    (stop : y = mate (M.tip k (!d)) ∨ ∃ i, ¬ B.free i y)
    (free : B.free j y) :
    ∃ e, ∀ l, l ∉ M.miss (B.X j) →
      Connect f (M.around (B.idx j) (B.X j)) y (M.pole l e) := by
  rcases stop with rfl | ⟨i,hit⟩
  · exact ⟨d,fun l h ↦ (M.outer _ _ (B.small j) l h k
      (fun m ↦ hk (M.mono (B.sub j) m)) d).2⟩
  obtain ⟨e,a,mark⟩ := B.mark hit
  refine ⟨e,fun l h ↦ ?_⟩
  obtain ⟨enter,exit⟩ := mark _ free l h
  cases e
  · simpa [read_false,mate_twice, Rack.around] using enter.connect.flip
  exact exit.connect

theorem advance {H : AddSubgroup G} (keep : Stays f γ R H l) :
    ∃ j, M.Move (B.idx j) (B.X j) := by
  obtain ⟨T,hub,_⟩ := keep B.Y B.size
  obtain ⟨k,hk⟩ := M.clean _ B.size
  have inT := (M.hub _ B.size _ hub k hk).2
  have trips (d : Bool) : ∃ v, (v = mate (M.tip k (!d)) ∨ ∃ j, ¬ B.free j v) ∧
      ∀ j, B.free j v → Connect f (M.around (B.idx j) (B.X j)) (M.tip k d) v := by
    obtain ⟨_,p⟩ := Trip.hub hub γ (inT d).2 (hub.stable _ (inT (!d)).2)
    exact B.first p
  choose z stop go using trips
  obtain ⟨j,h0,h1⟩ := B.third (z false) (z true)
  refine ⟨j,fun d ↦ ?_⟩
  have clear : B.free j (z d) := by cases d <;> assumption
  obtain ⟨e,ret⟩ := B.finish hk (stop d) clear
  exact ⟨e,fun a ha b hb ↦ ((M.outer _ _ (B.small j) a ha k
    (fun m ↦ hk (M.mono (B.sub j) m)) d).1.trans (go d j clear)).trans (ret b hb)⟩

end Batch

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

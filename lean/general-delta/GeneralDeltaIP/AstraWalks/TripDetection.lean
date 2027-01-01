import GeneralDeltaIP.AstraWalks.Approach

/-! # Character detection by completing one surviving piece -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}


theorem reverse_trip {a b : Bool} (h : trip N K J γ X a b g) : trip N K J γ X b a g := by
  obtain ⟨p,q,h,k,m,n,e⟩ := h
  have v := e.rev
  rw [mate_twice] at v
  exact ⟨_,_,k,h,n,m,v⟩

theorem phase_rule {a b : Bool} {u v : G}
    (aa : trip N K J γ X true true u) (bb : trip N K J γ X false false v)
    (ab : ∀ t, trip N K J γ X true false t → χ t = 1)
    (both : ∀ g h, trip N K J γ X true true g → trip N K J γ X false false h → χ (g+h) = 1)
    (e : trip N K J γ X a b g) :
    phase χ g = phase χ u - offset (phase χ u) a - offset (phase χ u) b := by
  have h (x y) (p : trip N K J γ X true true x) (q : trip N K J γ X false false y) :
      phase χ x + phase χ y = 0 := by rw [← map_add]; exact phase_zero.mpr (both _ _ p q)
  cases a <;> cases b <;> simp only [offset,↓reduceIte,Bool.false_eq_true,sub_zero,sub_self,zero_sub]
  · exact eq_neg_of_add_eq_zero_right (h _ _ aa e)
  · exact phase_zero.mpr (ab _ (reverse_trip e))
  · exact phase_zero.mpr (ab _ e)
  exact add_right_cancel ((h _ _ e bb).trans (h _ _ aa bb).symm)

theorem phase_join {u : G} {Z : Finset V}
    (d : ∀ a b t, trip N K J γ X a b t →
      phase χ t = phase χ u - offset (phase χ u) a - offset (phase χ u) b)
    (e : Contact F O Z l τ υ y)
    (a : Approach N K J γ X χ (phase χ u) x)
    (b : Approach N K J γ X χ (phase χ u) (mate y))
    (m : Walk N K J γ X (old x) (old y) g) :
    phase χ g = θ F (phase χ u) y - θ F (phase χ u) x := by
  obtain ⟨p,k,r,w,i⟩ := a
  obtain ⟨q,l,s,v,j⟩ := b
  have z := v.rev
  change Walk N K J γ X (old (mate (mate y))) (mate (depart q)) s at z
  rw [mate_twice] at z
  have t := d p.2 q.2 (r+g+s) ⟨p,q,rfl,rfl,k,l,(w.trans m).trans z⟩
  rw [map_add,map_add,i,j,e.theta] at t
  have b := congrArg (fun a ↦ a - (phase χ u - θ F (phase χ u) y - offset (phase χ u) q.2)
    - (θ F (phase χ u) x - offset (phase χ u) p.2)) t
  rw [add_sub_cancel_right,add_sub_cancel_left] at b
  rw [b]
  abel

theorem detection {pos : 0 < r} (m : Matches N K J) (b : F.Blank (N.cost γ))
    (c : O.Proper l τ υ) (z : 2*(s+1)+1 ≤ l) (l₁ : l ≤ τ) (l₂ : l ≤ υ)
    (safe : Usable F pos f O n) (h : 3*s ≤ n)
    (tests : ∀ χ : AddChar G ℂ, χ ≠ 1 → ∀ a, Offered F O f γ χ a l τ υ n) :
    detects N K J γ s := by
  intro X e W
  have cfg : Routing N K J γ X l τ υ := ⟨m,b,c,by omega,l₁,l₂⟩
  obtain ⟨P⟩ := cfg.under safe (by omega)
  have aa := cfg.aa P
  have bb := cfg.bb P
  refine ⟨⟨_,aa⟩,⟨_,bb⟩,?_⟩
  intro χ t
  by_contra! missing
  have r (a b g) : W a b g →
      phase χ g = phase χ P.bot - offset (phase χ P.bot) a - offset (phase χ P.bot) b :=
    phase_rule aa bb missing.1 missing.2
  have d : phase χ P.top = -phase χ P.bot := by simpa [offset] using r _ _ _ bb
  obtain ⟨x,y,g,u,v,k,p⟩ := tests χ t P.bot X.toLeft ((old_bound X).trans (by omega))
  exact k (phase_join r v (cfg.approach P d u) (cfg.approach P d v.reverse)
    (embed m cfg.ord p))

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns

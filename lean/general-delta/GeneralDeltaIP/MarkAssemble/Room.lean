import GeneralDeltaIP.MarkAssemble.Centers

/-! # Rooms consisting of arms, line intervals and auxiliary star centers -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Assembling

open Finset Function
open scoped Classical

variable {ι C V : Type} [Fintype ι] [Fintype C]
    {G : Ends ι V} {cog : Bool} {e : C → Fin 3 → ι} {a : C → Fin 3 → V}
    {s d m n : ℕ} {q : Fin s → C} {π : Fin s → Equiv.Perm (Fin 3)}
    {l : Fin m → V} {W : Set V} {K : Fin s → Fin 3 → Set V} {f : Fin s → Fin 3 → ℕ}
    {r : Fin n → Fin 3 → Fin s} {Z : Fin n → Fin 3 → Set ℕ}
    {i k : Fin n} {t : Fin s} {u : V}

def room (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V) (q : Fin s → C)
    (l : Fin m → V) (K : Fin s → Fin 3 → Set V) (r : Fin n → Fin 3 → Fin s)
    (Z : Fin n → Fin 3 → Set ℕ) (i : Fin n) : Set V :=
  {x | (∃ j h, x ∈ K (r i j) h) ∨ (∃ j, x ∈ track l (Z i j)) ∨
    ∃ j, j ≠ 1 ∧ IsStar G (e (q (r i j))) x (a (q (r i j)))}

theorem exclude (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) (ne : ∀ j, j ≠ 1 → t ≠ r i j) :
    u ∉ room G e a q l K r Z i := by
  rintro (⟨j,h,hit⟩|⟨j,hit⟩|⟨j,aux,other⟩)
  · exact no_arm net fan star _ _ hit
  · exact no_line fan star (track_range _ _ hit)
  exact different net fan star (ne j aux) 0 (other.2.2.1 0).incident.1

omit [Fintype ι] [Fintype C] in
theorem apart (zones : Zones f d m n r Z) (ne : i ≠ k) (a b : Fin 3) :
    r i a ≠ r k b := by
  intro eq
  exact ne (congrArg Prod.fst (zones.inj (a₁ := (i,a)) (a₂ := (k,b)) eq))

theorem share (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (zones : Zones f d m n r Z) (ne : i ≠ k) :
    room G e a q l K r Z i ∩ room G e a q l K r Z k ⊆ W := by
  rintro x ⟨hx,hy⟩
  have noHelper (b) (star : IsStar G (e (q (r k b))) x (a (q (r k b)))) : False :=
    exclude net fan star (fun _ _ ↦ apart zones ne.symm _ _) hx
  rcases hx with ⟨j,h,left⟩|⟨j,left⟩|⟨j,_,star⟩
  · rcases hy with ⟨b,c,right⟩|⟨b,right⟩|⟨b,_,star⟩
    · exact fan.sep _ _ _ _ (fun eq ↦ apart zones ne _ _ (congrArg Prod.fst eq)) ⟨left,right⟩
    · exact (Set.disjoint_left.mp (fan.free _ _) left (track_range _ _ right)).elim
    exact (noHelper b star).elim
  · rcases hy with ⟨b,c,right⟩|⟨b,right⟩|⟨b,_,star⟩
    · exact (Set.disjoint_left.mp (fan.free _ _) right (track_range _ _ left)).elim
    · have dis := fan.line.disjoint (zones.sep i j k b (by simp [ne]))
      exact (Set.disjoint_left.mp dis left right).elim
    exact (noHelper b star).elim
  exact (exclude net fan star (fun _ _ ↦ apart zones ne _ _) hy).elim

end GroupOptimization.GeneralDeltaIP.Mark.Assembling

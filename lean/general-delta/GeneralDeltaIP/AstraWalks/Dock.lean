import GeneralDeltaIP.AstraWalks.LongTransfers

/-! # Lifting the two switches after also deleting the ends of hit columns -/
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


structure Dock (N : Named f D) (K : Cut F O) (J : Split f (Port O)) (γ : I → G)
    (X : Finset (Site V O)) (pos : 0 < r) where
  outport : Port O
  inport : Port O
  outBit : outport.2 = true
  inBit : inport.2 = false
  outOk : intact F X outport.1.val
  inOk : intact F X inport.1.val
  j : Fin w
  k : Fin w
  jOk : intact F X j
  kOk : intact F X k
  bot : G
  top : G
  botWalk : Walk N K J γ X (depart outport) (mate (old (F.bottom pos j))) bot
  topWalk : Walk N K J γ X (depart inport) (old (F.top pos k)) top

namespace Routing
variable (cfg : Routing N K J γ X l τ υ) {pos : 0 < r}
include cfg

theorem under (h : Usable F pos f O m) (small : 3*X.card ≤ m) :
    Nonempty (Dock N K J γ X pos) := by
  have v : X.card < l := by have := cfg.margin;omega
  obtain ⟨e⟩ := Cuts.room cfg.box
  obtain ⟨i,o⟩ := someIntact F e v
  let p : Port O := (e i,true)
  let q : Port O := (e i,false)
  obtain ⟨⟨a,b,s⟩,⟨c,d,t⟩⟩ := h _ ((kill_size F pos X).trans small)
  change Crawl (directed f) (grounds F O (kill F pos X)) _ _ at s t
  have ap : intact F X a := survivor (pos := pos) (Or.inr (fun u ↦ s.1 (Or.inl u)))
  have bp : intact F X b := survivor (pos := pos) (Or.inr (fun u ↦ s.end_mem (Or.inl u)))
  have cp : intact F X c := survivor (pos := pos) (Or.inl (fun u ↦ t.1 (Or.inl u)))
  have dp : intact F X d := survivor (pos := pos) (Or.inl (fun u ↦ t.end_mem (Or.inl u)))
  have down : grounds F O (kill F pos X) ⊆ grounds F O X.toLeft := by
    intro x k m
    apply k
    rcases m with m|m
    · exact Or.inl (mem_union_left _ (mem_union_left _ m))
    exact Or.inr m
  obtain ⟨g,s'⟩ := (s.mono le_rfl down).gain γ
  obtain ⟨z,t'⟩ := (t.mono le_rfl down).gain γ
  have b' := (cfg.toBottom (p := p) pos o rfl ap).trans (embed cfg.name cfg.ord s')
  have a' := (cfg.fromTop (p := q) pos o rfl cp).rev
  rw [mate_twice] at a'
  have d' := a'.trans (embed cfg.name cfg.ord t')
  rw [zero_add] at b' d'
  exact ⟨⟨p,q,rfl,rfl,o,o,b,d,bp,dp,g,z,b',d'⟩⟩

theorem aa (P : Dock N K J γ X pos) : trip N K J γ X true true P.bot := by
  have a := cfg.toBottom pos P.outOk P.outBit P.jOk
  refine ⟨_,_,P.outBit,P.outBit,P.outOk,P.outOk,?_⟩
  simpa using P.botWalk.trans a.rev

theorem bb (P : Dock N K J γ X pos) : trip N K J γ X false false P.top := by
  have a := cfg.fromTop pos P.inOk P.inBit P.kOk
  refine ⟨_,_,P.inBit,P.inBit,P.inOk,P.inOk,?_⟩
  simpa using P.topWalk.trans a

end Routing
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns

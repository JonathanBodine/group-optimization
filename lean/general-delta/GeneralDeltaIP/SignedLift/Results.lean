import GeneralDeltaChallenges.SignedPaths

/-! # Odd signed paths as regular paths between opposite sheets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open GroupOptimization.GeneralDeltaIP.Flow Finset
open scoped Classical

namespace Lift

variable {V : Type} {G : Net V} {S T : Set V}

def bit (p : Bool) : ZMod 2 := if p then 1 else 0

def graph (G : Net V) : Digraph (State V) :=
  ⟨fun x y ↦ G.adj x.1 y.1 (bit x.2 - bit y.2)⟩

theorem display (G : Net V) : Displays (id : Dart V → Dart V) (graph G) := by
  constructor
  · intro x y h
    exact ⟨⟨x,y,G.ne h⟩,Or.inl ⟨rfl,rfl⟩⟩
  · intro x y h
    change G.adj y.1 x.1 (bit (!y.2) - bit (!x.2))
    have eq : ∀ p q, bit (!q) - bit (!p) = bit p - bit q := by decide
    rw [eq]
    exact G.symm h

def terminals [Fintype V] (T : Set V) : Finset (State V) :=
  univ.filter fun a ↦ a.1 ∈ T ∧ a.2 = false

theorem mem_terminals [Fintype V] {a : State V} :
    a ∈ terminals T ↔ a.1 ∈ T ∧ a.2 = false := by simp [terminals]

theorem sheet [Fintype V] (T : Set V) : Sheet (terminals T) := by
  intro a ha
  simp [mem_terminals,mate,(mem_terminals.mp ha).2]

theorem used_cons (a : State V) (L : List (State V)) :
    (used (a :: L) : Set V) = insert a.1 (used L : Set V) := by
  simp [used]

theorem read (a : State V) (L : List (State V))
    (chain : (a :: L).IsChain (graph G).Adj) (nd : ((a :: L).map Prod.fst).Nodup) :
    let z := (a :: L).getLast (by simp)
    Path G a.1 z.1 (bit a.2 - bit z.2) (used (a :: L)) := by
  induction L generalizing a with
  | nil =>
    simp [used]
    exact Trip.nil _
  | cons b L ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨away,rest⟩ := List.nodup_cons.mp nd
    have out : a.1 ∉ (used (b :: L) : Set V) :=
      fun h ↦ away (List.mem_toFinset.mp h)
    have path := Trip.step step out (ih b tail rest)
    rw [sub_add_sub_cancel] at path
    rw [used_cons]
    exact path

theorem project [Fintype V] {L : List (State V)}
    (reg : RegularPath (graph G) (terminals T) L) : Odd G T (used L) := by
  obtain ⟨chain,nd,ne,start,finish⟩ := reg
  cases L with
  | nil => exact (ne rfl).elim
  | cons a L =>
    obtain ⟨ha,fa⟩ := mem_terminals.mp start
    obtain ⟨hz,fz⟩ := mem_terminals.mp finish
    let z := (a :: L).getLast ne
    change a.2 = false at fa
    change (!z.2) = false at fz
    have last : z.2 = true := by simpa using fz
    have path : Path G a.1 z.1 (bit a.2 - bit z.2) (used (a :: L)) := read a L chain nd
    rw [fa,last,show bit false - bit true = 1 by decide] at path
    exact ⟨a.1,ha,z.1,hz,path⟩

/-- Starting on an arbitrary sheet, the trip determines the final sheet. -/
theorem build {w : Cost V} {x y : V} {b : ZMod 2} {d : ℕ}
    (trip : Trip G w x y b S d) (p : Bool) :
    ∃ L : List (State V), ((x,p) :: L).IsChain (graph G).Adj ∧
      (((x,p) :: L).map Prod.fst).Nodup ∧ (used ((x,p) :: L) : Set V) = S ∧
      let z := ((x,p) :: L).getLast (by simp)
      z.1 = y ∧ bit p - bit z.2 = b := by
  induction trip generalizing p with
  | nil x => exact ⟨[],by simp [used]⟩
  | @step x y z b c S d adj away _ ih =>
    have can : ∀ (r : ZMod 2) (s : Bool), ∃ t, bit s - bit t = r := by decide
    obtain ⟨q,hq⟩ := can b p
    obtain ⟨L,chain,nd,eq,last,label⟩ := ih q
    have step : (graph G).Adj (x,p) (y,q) := by
      change G.adj x y (bit p - bit q)
      rwa [hq]
    refine ⟨(y,q) :: L, List.isChain_cons_cons.mpr ⟨step,chain⟩,
      List.nodup_cons.mpr ⟨?_,nd⟩,?_,last,?_⟩
    · intro h
      apply away
      rw [← eq]
      exact List.mem_toFinset.mpr h
    · rw [used_cons,eq]
    · rw [← hq,← label,sub_add_sub_cancel]
      rfl

theorem realize [Fintype V] (odd : Odd G T S) :
    ∃ L, RegularPath (graph G) (terminals T) L ∧ (used L : Set V) = S := by
  obtain ⟨x,hx,y,hy,path⟩ := odd
  obtain ⟨L,chain,nd,eq,last,label⟩ := build path false
  refine ⟨(x,false) :: L,⟨chain,nd,by simp,mem_terminals.mpr ⟨hx,rfl⟩,
    mem_terminals.mpr ⟨?_,?_⟩⟩,eq⟩
  · exact last.symm ▸ hy
  · have end_bit : ∀ p, bit false - bit p = 1 → (!p) = false := by decide
    exact end_bit _ label

end Lift

theorem packing_of_ports (h : Flow.OddPathPacking) : Packing := by
  intro V _ G T k
  rcases h _ _ (Lift.display G) _ k (Lift.sheet T) with ⟨P,reg,apart⟩|⟨H,size,hit⟩
  · exact Or.inl ⟨fun i ↦ used (P i),fun i ↦ Lift.project (reg i),
      fun _ _ ne ↦ Finset.disjoint_coe.mpr (apart ne)⟩
  · refine Or.inr ⟨H,by rwa [Set.ncard_coe_finset],?_⟩
    intro S odd dis
    obtain ⟨L,reg,rfl⟩ := Lift.realize odd
    exact hit L reg (Finset.disjoint_coe.mp dis)

end GroupOptimization.GeneralDeltaIP.Signed

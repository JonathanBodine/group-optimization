import GroupOptimization.DeltaModularIP.Shared.Scenery.Divide

/-! # Bounding an exposed graph test by the original flag count -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

theorem test :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag LinkedTest in
    ∀ {E V N F I : Type} [Fintype E] [Fintype F] [Fintype I]
      (G : Scene E V) (S : Set E) (D : Set V) (q : N → V) (u : F → E) (i : I → E),
      Far G S D q u → Near G D i →
        graphTest (exposed G S q u) (G.a ∘ i) (G.b ∘ i) q (nonregularity (total G)) := testOf sample

theorem visible :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V I M N : Type} (G : Scene E V) (S : Set E) (p : M → V) (v : M → N)
      (D A B P : Set E) (c : V → V) (j : I → E) (X : Set V),
      Window G S p A B → Collapse G (A ∩ P) c → Strict (reroute G c) S p A B P j X →
      shown (restrictTo v (shore G S p)) D A B P (c ∘ G.a ∘ j) (c ∘ G.b ∘ j) := visibleOf windowFix

theorem before :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V F I M N : Type} [Fintype E] [Fintype F] [Fintype I]
      (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V)
      (D : Set V) (q : N → V) (u : F → E) (i : I → E),
      Window G S p A B → Collapse G (A ∩ P) c →
      Far (reroute G c) S D q u → Near (reroute G c) D i →
        graphTest (exposed (reroute G c) S q u) (c ∘ G.a ∘ i) (c ∘ G.b ∘ i) q
          (nonregularity (total G)) := by
  intro E V F I M N _ _ _ G S p A B P c D q u i win hc far near
  obtain ⟨sub,fixed,_⟩ := windowFix win hc
  obtain ⟨U,presents,bound⟩ := test (reroute G c) S D q u i far near
  rw [totalPin hc (fun _ h ↦ (sub h).1) fixed] at bound
  refine ⟨U,presents,bound.trans ?_⟩
  simpa only [Replication.copies_id] using Readout.copyFlags (total G) (A ∩ P) id

end GroupOptimization.DeltaModularIP.Shared.Scenery

/-! # Passing from graph windows to strip tests -/

namespace GroupOptimization.DeltaModularIP.Shared.Scenery

theorem toFan :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V M : Type} [Fintype E] [Fintype V]
      (G : Scene E V) (S : Set E) (p : M → V) (A B P : Set E) (c : V → V),
      Window G S p A B → Collapse G (A ∩ P) c → Fan (reroute G c) S p A B P →
      fanCut (shore G S p) A B P (nonregularity (total G)) := fanCutOf before

theorem toRing :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E V : Type} [Fintype E] [Fintype V] {n m : ℕ}
      (G : Scene E V) (S : Set E) (p : Fin (n+1) → V) (A B P : Set E) (c : V → V),
      Window G S p A B → Collapse G (A ∩ P) c → Ring (reroute G c) S p A B P m →
      ringCut (shore G S p) A B P (nonregularity (total G)) m := ringCutOf before

theorem thinOf :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V M N : Type} [Fintype V] (G : Scene E V) (S : Set E) (p : M → V)
      (v : M → N) (D A B P : Set E) (c : V → V) (w : ℕ), Window G S p A B →
      Collapse G (A ∩ P) c → narrow (restrictTo v (shore G S p)) D A B P w →
      thin (reroute G c) S p A B P w := by
  intro E V M N _ G S p v D A B P c w win hc narrow I _ j X Y Z L strict
  exact narrow _ _ Y Z L (visible G S p v D A B P c j X win hc strict)

theorem applyWindows :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V M : Type} [Fintype V] (G : Scene E V) (S : Set E) (p : M → V)
      (C : Scene E V → Set E → Set E → Set E → Prop)
      (L : Set E → Set E → Set E → Prop) (s w : ℕ),
      windows G S p C s w →
      (∀ A B P c, Window G S p A B → Collapse G (A ∩ P) c →
        C (reroute G c) A B P → L A B P) → strips (shore G S p) L s w := by
  intro E V M _ G S p C L s w wins pass J N _ _ q v D inj size _
  have few : (Set.range q).ncard ≤ s := by
    rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨A,B,win,dis,off,run⟩ := wins (Set.range q) few
  refine ⟨A,B,dis,off,?_⟩
  intro P sub narrow
  obtain ⟨c,hc⟩ := collapseExists G (A ∩ P)
  exact pass A B P c win hc (run P sub c hc (thinOf G S p v D A B P c w win hc narrow))

theorem site :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest in
    ∀ {E V : Type} [Fintype E] [Fintype V] {n m s w : ℕ}
      (G : Scene E V) (S : Set E) (p : Fin (n+1) → V) (D : Set V),
      Divide G S p D →
      (Fanned G S p s w ∨ (DiskOrder G.a G.b S p ∧ Ringed G S p m s w)) →
      Geometric (total G) S m s w := by
  intro E V _ _ n m s w G S p D div cases
  obtain ⟨support,shift,free,eq⟩ := splitResult G S p D div
  refine ⟨V,inferInstance,n,G.a,G.b,p,shore G S p,support,shift,free,eq,?_⟩
  rcases cases with fan | ⟨order,ring⟩
  · exact Or.inl (applyWindows G S p _ _ s w fan (toFan G S p))
  exact Or.inr ⟨order,applyWindows G S p _ _ s w ring (toRing G S p)⟩

end GroupOptimization.DeltaModularIP.Shared.Scenery

import GroupOptimization.DeltaModularIP.Shared.ReturnTest.ReturnStrip
import GroupOptimization.DeltaModularIP.Shared.Scenery.Site
import GroupOptimization.DeltaModularIP.Shared.Terrace.Induced

/-! # Fan tests with an arbitrary apex and repairs after physical pins -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Binary Block PairRepair Relations Exterior ReturnTest
open scoped Classical

theorem test :
    open Finset Matrix Module Function Cap Saturation in
    open WallGraph Traversal Grid Scenery Linkage Strip Cylinder in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ s : ℕ, ∃ w : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {k m e : ℕ},
      Prices k e m → ∀ (T : Relations.Rel E M) (o : M),
      strips T (fun A B P ↦ fanCut T A B P k) s w → levelTests T o s s e := by
  intro s
  obtain ⟨w,prep⟩ := Linkage.prepare (s + (s+1))
  refine ⟨w,?_⟩
  intro E M _ _ k m e price T o fan D _ J _ q inj _ size C card
  have small : Fintype.card ↥(insert o C) ≤ s+1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right card 1)
  obtain ⟨A,B,dis,off,get⟩ := fan q (merge o C) D inj size small
  obtain ⟨P,sub,same,_,cut⟩ := prep (restrictTo (merge o C) T) D A B q
    (Nat.add_le_add size small) dis off
  rw [← same]
  exact returnFan price T (merge o C) D A B P q inj off (get P sub cut)

theorem pin :
    open Finset Matrix Module Function Cap Saturation in
    open WallGraph Traversal Grid Scenery Linkage Strip Cylinder in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E) (b : ℕ),
      repair (dual T) b → repair (coeff T S) b := by
  rintro E M _ _ T S b ⟨R,even,gen,cost⟩
  refine ⟨center R (Sum.inl '' Sᶜ),fun x hx ↦ even x (cut_le _ _ hx),?_,?_⟩
  · intro D
    have more := gen (Sᶜ ∪ D)
    rw [attainable,Set.image_union,cut_union] at more
    exact more
  exact (distance_inf_le _ _ _).trans cost

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # The levels alternative with the height measured in grid vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem traverse :
    open WallGraph Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (i j w : ℕ)
      (P : Set E) (c : V → V),
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      Levels G S p H U f o t R → 0 < i → i ≤ j → j < n → 2*w+2 ≤ j+1-i →
      Collapse G (A ∩ P) c → thin (reroute G c) S p A B P w →
      Scenery.Fan (reroute G c) S p A B P := traverseOf clear

theorem fanned :
    open WallGraph Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (s w : ℕ),
      Levels G S p H U f o t R → (2*s+1)*(2*w+2) < n → Scenery.Fanned G S p s w := fannedOf traverse

theorem site :
    open WallGraph Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E : Type} [Fintype E] {n : ℕ} (W : Relations.Space E) (S : Set E) (s w m : ℕ),
      Placed W S n → (2*s+1)*(2*w+2) < n → ReturnTest.Geometric W S m s w := by
  rintro E _ n _ S s w m ⟨V,_,d,G,p,D,H,U,f,o,t,R,rfl,div,lv⟩ size
  exact Scenery.site G S p D div (.inl
    (fanned G S p H U _ o t R s w (adjust G S p H U f o t R lv) size))

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # The exterior of a sufficiently deep levels presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Scenery

theorem uniform :
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    open ReturnTest GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ k : ℕ, ∃ N b : ℕ, ∀ {E V M : Type} [Fintype E] [Fintype V] [Fintype M] [Nonempty M]
      {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V) (D : Set V)
      (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V),
      Divide G S p D → Layered G S p H U f o t R → N ≤ n →
      nonregularity (total G) ≤ k → repair (dual (shore G S p)) b := by
  intro k
  obtain ⟨e,m,_,price⟩ := ReturnTest.uniform k
  obtain ⟨b,applyBound⟩ := levelBound e
  let s := max (levelRows e) (levelInputs e)
  obtain ⟨w,trial⟩ := test s
  refine ⟨(2*s+1)*(2*w+2)+1,b,?_⟩
  intro E V M _ _ _ _ n G S p D H U f o t R div lv size flags
  obtain ⟨_,shift,free,_⟩ := splitResult G S p D div
  have fans := Terrace.fanned G S p H U _ o t R s w (adjust G S p H U f o t R lv) size
  let a : M := Classical.choice ‹Nonempty M›
  have small := trial (ReturnTest.pricesOf price flags) (shore G S p) a
    (applyWindows G S p _ _ s w fans (toFan G S p))
  apply applyBound (shore G S p) a shift free
  intro A base J _ q inj sub few C card
  exact small A base q inj sub (few.trans (le_max_left _ _)) C (card.trans (le_max_right _ _))

theorem joins :
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    open ReturnTest GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ k : ℕ, ∃ N b : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (W : Space E) (S : Set E),
      Placed W S n → N ≤ n → nonregularity W ≤ k →
        ∃ Z, Pair.Join Z S ∧ distance (dual W) Z ≤ b := by
  intro k
  obtain ⟨N,b,bound⟩ := uniform k
  refine ⟨N,b,?_⟩
  rintro E _ n _ S ⟨V,_,d,G,p,D,H,U,f,o,t,R,rfl,div,lv⟩ size flags
  have fixed := bound G S p D H U f o t R div lv size flags
  obtain ⟨support,_,_,eq⟩ := splitResult G S p D div
  rw [eq]
  exact vertexJoin G.a G.b p S _ _ support (pin _ _ _ fixed)

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

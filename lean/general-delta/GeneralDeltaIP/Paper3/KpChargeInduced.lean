import GeneralDeltaIP.Paper3.KpChargeSimultaneous
import GeneralDeltaIP.Paper3.KpReady

/-!
# Routing on the induced ordinary graph and restoring its unused leaves
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


open Signed Routing

variable {V I : Type} {G : Net V} {S D : Set V} {L : I → Set V}

def induced (G : Net V) (S : Set V) : Net S where
  adj x y b := G.adj x.val y.val b
  symm := fun _ _ _ h ↦ G.symm h
  ne := fun _ _ _ h eq ↦ G.ne h (congrArg Subtype.val eq)

theorem restricted_conn (conn : Connected G D) (sub : D ⊆ S) :
    Connected (induced G S) (Subtype.val ⁻¹' D) := by
  intro x hx y hy
  have reach := (conn x.val hx y.val hy).reaches
  have step (u : V) (h : Reaches G D x.val u) :
      ∃ v : S, v.val = u ∧ Signed.Joined (induced G S) (Subtype.val ⁻¹' D) x v := by
    induction h with
    | refl => exact ⟨x,rfl,Signed.Joined.refl hx⟩
    | @tail a b _ edge ih =>
      obtain ⟨v,rfl,walk⟩ := ih
      obtain ⟨⟨l,e⟩,mem⟩ := edge
      exact ⟨⟨b,sub mem⟩,rfl,walk.extend (b := l) e mem⟩
  obtain ⟨v,eq,path⟩ := step _ reach
  exact (Subtype.ext eq : v = y) ▸ path

theorem induced_robust (rob : Robust G S) :
    Connected (induced G S) Set.univ ∧ ∀ x, Connected (induced G S) {x}ᶜ := by
  constructor
  · have all : (Subtype.val : S → V) ⁻¹' S = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ x.property
    rw [← all]
    exact restricted_conn rob.linked Set.Subset.rfl
  intro x
  have eq : (Subtype.val : S → V) ⁻¹' (S \ {x.val}) = {x}ᶜ := by
    ext y
    exact ⟨fun h e ↦ h.2 (congrArg Subtype.val (show y = x from e)),
      fun h ↦ ⟨y.property,fun eq ↦ h (Subtype.ext eq)⟩⟩
  rw [← eq]
  exact restricted_conn (rob.remove x.val) Set.sdiff_subset

def trim (S : Set V) (L : I → Set V) (i : I) := (Subtype.val : S → V) ⁻¹' L i

theorem induced_full (full : Full G L) (sub : ∀ i, L i ⊆ S) :
    Full (induced G S) (trim S L) := by
  refine ⟨?_,?_,fun i ↦ restricted_conn (full.2.2.1 i) (sub i),?_⟩
  · intro i
    obtain ⟨x,hx⟩ := full.1 i
    exact ⟨⟨x,sub i hx⟩,hx⟩
  · exact fun _ _ ne ↦ Set.disjoint_left.mpr fun _ h k ↦ Set.disjoint_left.mp (full.2.1 ne) h k
  intro i j ne
  obtain ⟨b,x,hx,y,hy,e⟩ := full.2.2.2 _ _ ne
  exact ⟨b,⟨x,sub i hx⟩,hx,⟨y,sub j hy⟩,hy,e⟩

def restore (S : Set V) (D : I → Set S) := fun i ↦ Subtype.val '' D i

theorem restore_full {D : I → Set S} (full : Full (induced G S) D)
    (cover : (⋃ i, D i) = Set.univ) : Full G (restore S D) ∧ (⋃ i, restore S D i) = S := by
  refine ⟨⟨fun i ↦ (full.1 i).image _,?_,?_,?_⟩,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact Set.disjoint_left.mp (full.2.1 ne) hx ((Subtype.ext eq : y = x) ▸ hy)
  · intro i
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact lift_path Subtype.val (fun _ _ _ e ↦ e) (fun z hz ↦ ⟨z,hz,rfl⟩)
      (full.2.2.1 _ _ hx _ hy)
  · intro i j ne
    obtain ⟨b,x,hx,y,hy,e⟩ := full.2.2.2 _ _ ne
    exact ⟨b,x.val,⟨x,hx,rfl⟩,y.val,⟨y,hy,rfl⟩,e⟩
  ext v
  constructor
  · intro h
    obtain ⟨_,x,_,rfl⟩ := Set.mem_iUnion.mp h
    exact x.property
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show (⟨v,h⟩ : S) ∈ ⋃ i, D i by rw [cover]; trivial)
  exact Set.mem_iUnion.mpr ⟨i,⟨v,h⟩,hi,rfl⟩

/-- Every discarded vertex is isolated or has one neighbor, in the body. -/
def Leaves (G : Net V) (S : Set V) :=
  ∀ x ∉ S, ∀ y b, G.adj x y b → y ∈ S ∧ ∀ z d, G.adj x z d → y = z

theorem low_induced [Fintype V] {Z : Set V} {r : ℕ} (leaves : Leaves G S)
    (kept : ∀ i, L i ⊆ S) (marks : Z ⊆ S)
    (low : Low (induced G S) (trim S L) (Subtype.val ⁻¹' Z) r) : Low G L Z r := by
  obtain ⟨A,B,⟨cut,sub,i,miss⟩,small⟩ := low
  let U := Subtype.val '' A
  let X := U ∪ {x | x ∉ S ∧ ∃ y ∈ U, ∃ b, G.adj x y b}
  let Y := Subtype.val '' B ∪ (Sᶜ \ X)
  have inside {x} (xs : x ∈ S) (hx : x ∈ X) : (⟨x,xs⟩ : S) ∈ A := by
    obtain ⟨a,ha,eq⟩ := hx.resolve_right fun h ↦ h.1 xs
    exact (Subtype.ext eq : a = ⟨x,xs⟩) ▸ ha
  refine ⟨X,Y,⟨⟨?_,?_⟩,?_,i,?_⟩,?_⟩
  · intro x
    by_cases xs : x ∈ S
    · rcases cut.cover ⟨x,xs⟩ with h|h
      · exact .inl (.inl ⟨⟨x,xs⟩,h,rfl⟩)
      exact .inr (.inl ⟨⟨x,xs⟩,h,rfl⟩)
    by_cases xx : x ∈ X
    · exact .inl xx
    exact .inr (.inr ⟨xs,xx⟩)
  · intro x y b edge hx off
    rcases hx with ⟨u,hu,rfl⟩|⟨xs,v,hv,d,e⟩
    · by_cases ys : y ∈ S
      · have no : u ∉ B := fun h ↦ off (.inl ⟨u,h,rfl⟩)
        exact .inl ⟨⟨y,ys⟩,cut.edge (b := b) edge hu no,rfl⟩
      exact .inr ⟨ys,u.val,⟨u,hu,rfl⟩,b,G.symm edge⟩
    exact .inl ((leaves _ xs _ _ e).2 y b edge ▸ hv)
  · exact fun x hx ↦ .inl ⟨⟨x,marks hx⟩,sub hx,rfl⟩
  · exact Set.disjoint_left.mpr fun _ h k ↦
      Set.disjoint_left.mp miss (show (⟨_,kept i h⟩ : S) ∈ trim S L i from h) (inside (kept i h) k)
  have incl : X ∩ Y ⊆ Subtype.val '' (A ∩ B) := by
    rintro x ⟨hx,hb|hn⟩
    · obtain ⟨u,hu,rfl⟩ := hb
      exact ⟨u,⟨inside u.property hx,hu⟩,rfl⟩
    exact (hn.2 hx).elim
  exact (Set.ncard_le_ncard incl).trans ((Set.ncard_image_le (f := Subtype.val)).trans small)

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3

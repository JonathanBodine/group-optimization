import GeneralDeltaIP.AstraDisk.CellContact

/-! # Attaching half-cells and retaining the required edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Grid
open scoped Classical

namespace Clusters

variable {n m c v e k : ℕ} {X Y : Set (Vertex n)} {A B : Set (Vertex m)}
    {f h : ℕ → ℕ} {g : Vertex n → GroupPair c} {p q : Vertex n}
    {i j : Vertex m} {a b : Fin e → Fin v}
    {M : Marking c v e} {d : Directions e} {cut : Fin e → ℕ}
    {L : Vertex n → Vertex m} {o : Bool × Bool}

open Interior (left right)

lemma bridge.expand {X' Y' : Set (Vertex n)} (h : bridge X Y) (u : X ⊆ X') (v : Y ⊆ Y') :
    bridge X' Y' := by
  obtain ⟨i,k|k⟩ := h
  · exact ⟨i,.inl ⟨u k.1,v k.2⟩⟩
  exact ⟨i,.inr ⟨v k.1,u k.2⟩⟩

lemma bridge.rev (h : bridge X Y) : bridge Y X :=
  let ⟨i,k⟩ := h
  ⟨i,k.symm⟩

lemma bridge.values (h : bridge X Y) {U : Set (Vertex n)} (s : X ⊆ U) (t : Y ⊆ U)
    {w : Relations.Bits (Vertex n)} (f : ∀ i, left i ∈ U → right i ∈ U → w (left i) = w (right i)) :
    ∃ p ∈ X, ∃ q ∈ Y, w p = w q := by
  obtain ⟨i,k|k⟩ := h
  · exact ⟨_,k.1,_,k.2,f i (s k.1) (t k.2)⟩
  exact ⟨_,k.2,_,k.1,(f i (t k.1) (s k.2)).symm⟩

lemma bridge.from_split {U : Set (Vertex n)} (u : tied U) (h : X.Nonempty) (k : Y.Nonempty)
    (eq : X ∪ Y = U) (dis : Disjoint X Y) : bridge X Y := by
  obtain ⟨p,v⟩ := h
  obtain ⟨q,z⟩ := k
  by_contra no
  have step (e) (l : left e ∈ U) (r : right e ∈ U) : left e ∈ X ↔ right e ∈ X :=
    ⟨fun m ↦ (eq.ge r).resolve_right (fun n ↦ no ⟨e,.inl ⟨m,n⟩⟩),
     fun n ↦ (eq.ge l).resolve_right (fun m ↦ no ⟨e,.inr ⟨m,n⟩⟩)⟩
  have m := u (fun y ↦ if y ∈ X then 1 else 0) (fun e l r ↦ by simp [step e l r])
    _ (eq.le (.inl v)) _ (eq.le (.inr z))
  simp [v,Set.disjoint_left.mp dis.symm z] at m

lemma faces.join (f : faces A i o) (l : Lift L) (x : L ⁻¹' A ⊆ X)
    (u : half L i o k ⊆ X) (z : p ∈ half L i o k)
    {w : Relations.Bits (Vertex n)} (s : ∀ i, left i ∈ X → right i ∈ X → w (left i) = w (right i)) :
    ∃ q ∈ L ⁻¹' A, w p = w q := by
  obtain ⟨q,b,r,h,e⟩ := (f.contact l ⟨p,z⟩).values x u s
  have t : tied (half L i o k) := ((l.mono.fiber i).half o k).tied
  exact ⟨q,b,(t w (fun _ a b ↦ s _ (u a) (u b)) p z r h).trans e.symm⟩

lemma faces.direct (f : faces A i o) (l : Lift L) :
    bridge (L ⁻¹' A) (L ⁻¹' {i}) := by
  obtain ⟨j,h,q,_⟩ := f
  exact l.bridge (q.expand (singleton_subset_iff.mpr h) Subset.rfl)

lemma faces.both (a : faces A i o) (b : faces B i (turn o)) (l : Lift L)
    (xa : L ⁻¹' A ⊆ X) (yb : L ⁻¹' B ⊆ Y) (x : half L i o k ⊆ X)
    (y : half L i (turn o) k ⊆ Y) : bridge X Y := by
  have eq : half L i o k ∪ half L i (turn o) k = L ⁻¹' {i} := by
    ext p
    simp only [half,mem_union,mem_ofPred_eq,low.turn]
    tauto
  by_cases h : (half L i o k).Nonempty
  · by_cases t : (half L i (turn o) k).Nonempty
    · refine (bridge.from_split (l.mono.fiber i).tied h t eq ?_).expand x y
      exact Set.disjoint_left.mpr fun _ m n ↦ low.turn.mp n.2 m.2
    exact (b.direct l).rev.expand (fun _ p ↦ x ((eq.ge p).resolve_right
      (fun z ↦ t ⟨_,z⟩))) yb
  exact (a.direct l).expand xa (fun _ p ↦ y ((eq.ge p).resolve_left (fun z ↦ h ⟨_,z⟩)))

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk

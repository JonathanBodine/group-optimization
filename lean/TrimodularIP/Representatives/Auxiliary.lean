import TrimodularIP.Representatives.Distant

/-! # The auxiliary signed graph, Lemma 4.6, Step 3

Allow every edge witnessed by a signed circuit on at most four cheap
blocks. Trim each witness to the component actually containing the circuit.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}
  {E : κ → κ → ℤ → Prop} {m n l k : ℕ} {v : ℕ → κ} {w : ℕ → ℤ}

def Block (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (q : ι → ℤ) :=
  Cheap V c δ q ∧ markCount F q = 2

def Small (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (A : Finset (ι → ℤ)) :=
  A.card ≤ 4 ∧ ∀ q ∈ A, Block V F c δ q

def Gamma (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (a b : κ) (z : ℤ) : Prop :=
  ∃ A, Small V F c δ A ∧ PairEdge (inside V (blocks A)) F a b z

theorem gamma_signed (hg : UnitSpace (graph V F)) : SignedEdges (Gamma V F c δ) := by
  constructor
  · rintro a b z ⟨A,ha,h⟩
    exact ⟨A,ha,(pair_signed (unit_graph_inside hg _)).symm h⟩
  · rintro a b z ⟨A,_,h⟩
    exact (pair_signed (unit_graph_inside hg _)).sign h

theorem Block.active (hb : Block V F c δ q) : ∃ a, F a ⬝ᵥ q ≠ 0 := by
  by_contra! h
  have he := hb.2
  simp [markCount,h] at he

theorem Small.near (hs : Small V F c δ A) (hv : UnitSpace V)
    (hq : Circuit (inside V (blocks A)) q) (hr : Circuit (inside V (blocks A)) r)
    (hi : q i ≠ 0) (hj : r j ≠ 0) (he : j ∈ piece (inside V (blocks A)) i)
    (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ r ≠ 0) :
    Near (Gamma V F c δ) a b := by
  by_cases hab : a = b
  · exact .inl hab
  have hu := unit_inside hv (blocks A)
  have h1 := circuit_restrict hq (circuit_piece hq hi)
  have h2 := circuit_restrict hr (circuit_piece hr hj)
  rw [← piece_eq hu he] at h2
  obtain ⟨z,v,hw⟩ := pair_exists (unit_inside hu _) (connectedPiece hu i) h1 h2 hab ha hb
  exact .inr ⟨z,A,hs,v,hw.out⟩

theorem Gamma.trim (he : Gamma V F c δ a b z) (hv : UnitSpace V) :
    ∃ A, Small V F c δ A ∧ PairEdge (inside V (blocks A)) F a b z ∧
      ∀ r ∈ A, ∀ d, F d ⬝ᵥ r ≠ 0 → Near (Gamma V F c δ) a d := by
  obtain ⟨A,hs,q,hq⟩ := he
  obtain ⟨i,hi⟩ := exists_coord hq.circ.elementary.ne
  have hi' : q i ≠ 0 := by simpa using hi
  let T := A.filter fun r ↦ ∃ j, r j ≠ 0 ∧ j ∈ piece (inside V (blocks A)) i
  have ht : T ⊆ A := filter_subset _ _
  refine ⟨T, ⟨(card_le_card ht).trans hs.1,fun r hr ↦ hs.2 r (ht hr)⟩,
    ⟨q,hq.out.restrict ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨r,hr,hr'⟩ := hq.supported hj
    exact ⟨r,mem_filter.mpr ⟨hr,j,hr',circuit_piece hq.circ hi' hj⟩,hr'⟩
  · intro r hr d hd
    obtain ⟨hr',j,hj,hij⟩ := mem_filter.mp hr
    exact hs.near hv hq.circ (circuit_restrict (hs.2 r hr').1.circuit (block_subset hr'))
      hi' hj hij hq.left hd

def SeparatedMarks (F : κ → ι → ℤ) (A : Finset (ι → ℤ)) : Prop :=
  ∀ q ∈ A, ∀ r ∈ A, q ≠ r → ∀ a, F a ⬝ᵥ q ≠ 0 → F a ⬝ᵥ r = 0

theorem Shortest.separated (hh : Shortest (Gamma V F c δ) n v w)
    (hv : UnitSpace V) (hg : UnitSpace (graph V F)) (hs : Small V F c δ A)
    (f : (ι → ℤ) → ℕ) (hf : ∀ q ∈ A, f q < n)
    (hd : ∀ q ∈ A, ∀ r ∈ A, q ≠ r → Far n (f q) (f r))
    (hn : ∀ q ∈ A, ∀ a, F a ⬝ᵥ q ≠ 0 → Near (Gamma V F c δ) (v (f q)) a) :
    Apart (inside V (blocks A)) A ∧ SeparatedMarks F A := by
  have far {q r} (hq : q ∈ A) (hr : r ∈ A) (hne : q ≠ r)
      {a b} (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ r ≠ 0) :=
    hh.far (gamma_signed hg) (hf _ hq) (hf _ hr) (hd _ hq _ hr hne) (hn _ hq _ ha) (hn _ hr _ hb)
  constructor
  · intro q hq r hr hne i hi j hj hij
    obtain ⟨a,ha⟩ := (hs.2 _ hq).active
    obtain ⟨b,hb⟩ := (hs.2 _ hr).active
    exact far hq hr hne ha hb (hs.near hv
      (circuit_restrict (hs.2 _ hq).1.circuit (block_subset hq))
      (circuit_restrict (hs.2 _ hr).1.circuit (block_subset hr)) hi hj hij ha hb)
  · intro q hq r hr hne a ha
    by_contra hb
    exact far hq hr hne ha hb (.inl rfl)

end GroupOptimization.TrimodularIP.Representatives

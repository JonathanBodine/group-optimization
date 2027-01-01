import GeneralDeltaIP.AstraWalks.IsolatedSite

/-! # Disjoint site sets give vertex-disjoint negative edge sets -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}
open Rational
variable {δ : Diff (Link f p) ℂ} {v : V} {e : Transition f p}
  {t : Two (FieldOf f p)} {o : Node I P}

variable [Fintype I]

theorem greedy_sites (pack : FewCycles f q) (A : Finset J) (X : J → Finset V)
    (neg : ∀ j ∈ A, Trails.Negative f (within f (X j)))
    (lim : ∀ i ∈ A, (A.filter fun j ↦ ¬ Disjoint (X j) (X i)).card ≤ b₀) :
    A.card ≤ q*(b₀+1) := by
  let H := A.powerset.filter fun S : Finset J ↦ (S : Set J).Pairwise fun i j ↦ Disjoint (X i) (X j)
  obtain ⟨B,k,m⟩ := exists_max_image H card ⟨∅,by simp [H]⟩
  obtain ⟨sub,d⟩ := mem_filter.mp k
  have l := mem_powerset.mp sub
  have small : B.card ≤ q := by
    rw [← Fintype.card_coe]
    exact pack (fun j : B ↦ within f (X j)) (fun j ↦ neg j (l j.property))
      (fun i j n ↦ Disjoint.mono within_sub within_sub (d i.property j.property (mt Subtype.ext n)))
  let F i := insert i (A.filter fun j ↦ ¬ Disjoint (X j) (X i))
  have cover : A ⊆ B.biUnion F := by
    intro j h
    by_contra no
    have n (i) (x : i ∈ B) : j ∉ F i := fun u ↦ no (mem_biUnion.mpr ⟨i,x,u⟩)
    have fresh : j ∉ B := fun m ↦ n j m (mem_insert_self ..)
    have dis (i) (x : i ∈ B) : Disjoint (X j) (X i) :=
      by_contra fun a ↦ n i x (mem_insert_of_mem (mem_filter.mpr ⟨h,a⟩))
    have t : insert j B ∈ H := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset h l),?_⟩
      intro u a v b ne
      rcases mem_insert.mp a with rfl|aa <;> rcases mem_insert.mp b with rfl|bb
      · contradiction
      · exact dis _ bb
      · exact (dis _ aa).symm
      exact d aa bb ne
    have z := m _ t
    rw [card_insert_of_notMem fresh] at z
    omega
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ B, (b₀+1) := sum_le_sum fun i h ↦
      (card_insert_le _ _).trans (Nat.add_le_add_right (lim i (l h)) _)
    _ = B.card*(b₀+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ small

attribute [local instance 2000] gaugeExistential

variable [Fintype P] [Fintype V]

theorem site_negative (hd : Partial δ)
    (free : objFree (transfer f p) (discrepancy f p γ ψ g) o)
    (rep : basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) o t)
    (nz : offDiagonal t) : Trails.Negative f (within f (vertexSet δ t)) := by
  rintro ⟨σ,h⟩
  obtain ⟨c,pos,flip,m⟩ := site_gauge (K := FieldOf f p) (f := f) (X := vertexSet δ t)
    (σ := σ) (fun i hi ↦ h i (mem_filter.mpr ⟨mem_univ _,hi⟩)) p
  exact offDiagonal_obstruction rep free nz (gauge (dirs f p) δ c) (inert c flip m)
    c (fun i ↦ c (leaf i)) flip pos (gauge_transfer hd c) (gauge_paint hd c) (gauge_disc hd c)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports

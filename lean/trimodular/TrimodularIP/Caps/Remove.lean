import TrimodularIP.Caps.NewPair
import TrimodularIP.Linkage.ShiftNo

/-! # Removing a marked triple (Claim 7.E) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' T' S' : Finset ι'} {μ : Fin n → ℝ}
  {m : SitesMap D F D' F' (thirdStep q) I I'}


variable {h : LocalData D F γ I} {h' : LocalData D' F' γ' I'}

/-- The old and new systems share the physical face via the given chart.
The equalities for surviving rows specify the form as well as its coverage. -/
structure Removed (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (m : SitesMap D F D' F' (thirdStep q) I I') (T : Finset ι) : Prop where
  vertex : Positive.Vertex D F (thirdStep q)
  distinct : thirdStep q ≠ 0
  face : wt D I (thirdStep q) = 0
  excludes : Excludes D' F' γ'
  global : ∀ μ, Global h μ → ∃ y, m.point y = μ ∧ Global h' y ∧ wt D' I' y = wt D I μ
  hit : ∀ S S', m.Correspond S S' → (Hit h S ↔ Hit h' S')
  unmark : ∀ T', m.Correspond T T' → ¬ Marked D' I' T'
  keep : ∀ s, Free D I (centered F s) → (¬ ∀ i ∈ T, Through D F I s i) →
    ∃ s', Free D' I' (centered F' s') ∧ (∀ y, centered F' s' y = centered F s (m.L y)) ∧
      ∀ i : I, Through D F I s i.val ↔ Through D' F' I' s' (m.e i).val

def Removable (h : LocalData D F γ I) (T : Finset ι) :=
  ∃ (q : Fin n → ℤ) (ι' κ' : Type) (_ : Fintype ι') (_ : Fintype κ')
    (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ)
    (γ' : Fin n → ℤ) (I' : Finset ι') (m : SitesMap D F D' F' (thirdStep q) I I')
    (h' : LocalData D' F' γ' I'), Removed h h' m T

theorem tripleWitness (h : LocalData D F γ I) (hx : Excludes D F γ) (hc : Complete h)
    (hm : Marked D I T) : Single D F I T := by
  have hs : T ⊆ I := by
    obtain ⟨_,_,_,he⟩ := hm
    rw [← he];exact filter_subset _ _
  obtain ⟨a,b,_,hab,_,_⟩ := tripleIndices hm.1
  obtain ⟨r,pr⟩ := pairRow (hc _ (hs a.property) _ (hs b.property) (Subtype.val_injective.ne hab))
  exact ⟨r,pr.free,markedThrough h hx hm a.property b.property (Subtype.val_injective.ne hab) pr⟩

theorem removeAt (U : PrivateAt D F I T l u) (hx : Excludes D F γ) (hc : Complete h)
    (hm : Marked D I T) (hg : Generic D c) (hu : Selected D I (leafIndex T l) u c) :
    Removable h T := by
  obtain ⟨r,hf,hr⟩ := tripleWitness h hx hc hm
  obtain ⟨q,A⟩ := U.ray h hx hm hf hr hg hu
  obtain ⟨hv,hw,ι',κ',fi,fk,D',F',γ',I',m,h',hx',H⟩ :=
    Projection.shift h hx A.ray A.kernel A.one
  have distinct : thirdStep q ≠ 0 := by
    intro hq
    have eq := congrArg (centered F r) hq
    rw [thirdStep,map_smul,A.one,map_zero,smul_eq_mul] at eq
    norm_num at eq
  exact ⟨q,ι',κ',fi,fk,D',F',γ',I',m,h',hv,distinct,hw,hx',H,fun _ _ hs ↦ hs.hit h h',
    fun _ ht ↦ A.unmark h hx h' hx' ht hm hf hr,fun _ ↦ A.keep h h' m⟩

theorem remove (L : Leaves D F I T l) (hx : Excludes D F γ) (hc : Complete h)
    (hm : Marked D I T) : Removable h T := by
  obtain ⟨_,_,hg,hu,U⟩ := L.selection h hx
  exact removeAt U hx hc hm hg hu

end GroupOptimization.TrimodularIP.Caps

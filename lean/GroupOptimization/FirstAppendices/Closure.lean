module

public import GroupOptimization.FirstAppendices.Reward
public import GroupOptimization.FirstAppendices.Undirected

/-!
# Closure instance with six vertices per block

The terminals are counted explicitly. The two classes of constraints
enforce all-or-none groups and the implications to ordinary points.
-/

@[expose] public section

namespace GroupOptimization.Witt.Cut

open Finset Undirected

abbrev Node := Bool ⊕ Point ⊕ (Index × Fin 6)

instance nodeEq : DecidableEq Node := instDecidableEqSum

theorem count : Fintype.card Node = 4579 := by
  simp only [Node,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,point_count,
    Fintype.card_fin]
  decide

def s : Node := .inl false
def t : Node := .inl true
def orig (x : Point) : Node := .inr (.inl x)
def aux (i : Index) (k : Fin 6) : Node := .inr (.inr (i,k))

def ground (A : Finset Node) := univ.filter fun x ↦ orig x ∈ A
def groups (A : Finset Node) := univ.filter fun i ↦ aux i 0 ∈ A

def side (X : Finset Point) (Y : Finset Index) : Finset Node :=
  ({false} : Finset Bool).disjSum (X.disjSum (Y ×ˢ (univ : Finset (Fin 6))))

@[simp] theorem orig_side {x : Point} {X : Finset Point} {Y : Finset Index} :
    orig x ∈ side X Y ↔ x ∈ X := by simp [orig,side]

@[simp] theorem aux_side {i : Index} {k : Fin 6} {X : Finset Point} {Y : Finset Index} :
    aux i k ∈ side X Y ↔ i ∈ Y := by simp [aux,side]

@[simp] theorem ground_side (X : Finset Point) (Y : Finset Index) :
    ground (side X Y) = X := by ext; simp [ground]

@[simp] theorem groups_side (X : Finset Point) (Y : Finset Index) :
    groups (side X Y) = Y := by ext; simp [groups]

theorem side_count (X : Finset Point) (Y : Finset Index) :
    (side X Y).card = 1 + (X.card + Y.card * 6) := by simp [side]

theorem side_empty : side ∅ ∅ = {s} := by
  ext v
  rcases v with b|x|⟨i,k⟩ <;> simp [side,s]

def Rule (r : Node × Node) : Prop :=
  (∃ i k, r = (aux i 0,aux i k) ∨ r = (aux i k,aux i 0)) ∨
  ∃ i x, x ∈ forced i ∧ r = (aux i 0,orig x)

def Valid (A : Finset Node) := ∀ r, Rule r → ¬ Broken A r

theorem side_valid {X : Finset Point} {Y : Finset Index}
    (h : ∀ i ∈ Y, forced i ⊆ X) : Valid (side X Y) := by
  intro r hr
  rcases hr with ⟨i,k,rfl|rfl⟩|⟨i,x,hx,rfl⟩
  · simp [Broken]
  · simp [Broken]
  · simpa [Broken] using (show i ∈ Y → x ∈ X from fun hi ↦ h _ hi hx)

variable {A : Finset Node}

theorem Valid.all (h : Valid A) (i : Index) (k : Fin 6) :
    aux i k ∈ A ↔ i ∈ groups A := by
  simp only [groups,mem_filter,mem_univ,true_and]
  exact ⟨fun hk ↦ Classical.byContradiction fun hn ↦
      h (aux i k,aux i 0) (.inl ⟨i,k,.inr rfl⟩) ⟨hk,hn⟩,
    fun h₀ ↦ Classical.byContradiction fun hn ↦
      h (aux i 0,aux i k) (.inl ⟨i,k,.inl rfl⟩) ⟨h₀,hn⟩⟩

theorem Valid.force (h : Valid A) {i : Index} (hi : i ∈ groups A) :
    forced i ⊆ ground A := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  exact h (aux i 0,orig x) (.inr ⟨i,x,hx,rfl⟩) ⟨(mem_filter.mp hi).2,hn⟩

theorem Valid.rebuild (h : Valid A) (hs : s ∈ A) (ht : t ∉ A) :
    side (ground A) (groups A) = A := by
  have hm : s ∈ side (ground A) (groups A) ∧ t ∉ side (ground A) (groups A) :=
    by simp [side,s,t]
  ext v
  rcases v with b|x|⟨i,k⟩
  · cases b
    · change s ∈ side _ _ ↔ s ∈ A
      exact iff_of_true hm.1 hs
    change t ∈ side _ _ ↔ t ∈ A
    exact iff_of_false hm.2 ht
  · change orig x ∈ side _ _ ↔ orig x ∈ A
    simp [ground]
  · exact aux_side.trans (h.all i k).symm

end GroupOptimization.Witt.Cut

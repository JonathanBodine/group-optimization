import GeneralDeltaIP.Paper3.KpExtractRoot

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k n : ℕ} {U V R A : Space E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {T : E → Set M} {good : E → (M → Word k) → Prop} {Γ : Space (Fin k)}
  {h : E → M → Word k} {p : M ⊕ E → Word k} {r : E → M}
  {J : E → Set E} {slot : E → M → E}

variable {I H : Type} {D : I → Set (M ⊕ E)}
  {i : E} {j : I} {W : Set (M ⊕ E)}


abbrev LinkAt (T : E → Set M) (r : E → M) (W : Set (M ⊕ E)) :=
  {z : E × M // Used T r W z.1 z.2}

def src (z : LinkAt T r W) := r z.val.1
def dst (z : LinkAt T r W) := z.val.2

def label (h : E → M → Word k) (p : M ⊕ E → Word k) (z : LinkAt T r W) :=
  h z.val.1 (src z) + h z.val.1 (dst z) + p (.inl (src z)) + p (.inl (dst z))

def base (r : E → M) : M ⊕ E → M := Sum.elim id r

theorem inside (attached : Attached T h p D r) {x : M ⊕ E} (hx : x ∈ D j) :
    Sum.inl (base r x) ∈ D j := by
  cases x with
  | inl => exact hx
  | inr => exact (attached _ _ hx).1

theorem gain {v : M} {γ : Word k} {b : ZMod 2}
    (attached : Attached T h p D r) (hi : Sum.inr i ∈ D j)
    (edge : (net T h p γ).adj (.inr i) (.inl v) b) :
    h i (r i) + h i v + p (.inl (r i)) + p (.inl v) = γ := by
  have first : h i (r i) + p (.inr i) + p (.inl (r i)) = 0 := (attached _ _ hi).2.2.2
  calc
    _ = (h i (r i) + p (.inr i) + p (.inl (r i))) +
        (h i v + p (.inr i) + p (.inl v)) := by
      rw [show ∀ a c d e t : Word k, a + t + c + (d + t + e) =
        a + d + c + e + (t+t) from fun _ _ _ _ _ ↦ by ac_rfl,twice,add_zero]
    _ = γ := by rw [first,zero_add,edge.2.2]

theorem wire {x y : M ⊕ E} {γ : Word k} {b : ZMod 2} {l : I}
    (attached : Attached T h p D r) (sub : ∀ i, D i ⊆ W)
    (hx : x ∈ D j) (hy : y ∈ D l) (edge : (net T h p γ).adj x y b)
    (ne : base r x ≠ base r y) :
    ∃ z : LinkAt T r W, label h p z = γ ∧
      ((src z = base r x ∧ dst z = base r y) ∨ (src z = base r y ∧ dst z = base r x)) := by
  cases x <;> cases y
  · exact False.elim edge
  · rename_i v i
    exact ⟨⟨(i,v),edge.1,ne,sub l hy,sub l (attached _ _ hy).1,sub j hx⟩,
      gain attached hy ((net T h p γ).symm edge),.inr ⟨rfl,rfl⟩⟩
  · rename_i i v
    exact ⟨⟨(i,v),edge.1,ne.symm,sub j hx,sub j (attached _ _ hx).1,sub l hy⟩,
      gain attached hx edge,.inl ⟨rfl,rfl⟩⟩
  · exact False.elim edge

def internal (D : I → Set (M ⊕ E)) (h : E → M → Word k) (p : M ⊕ E → Word k) :
    Set (LinkAt T r W) :=
  {z | (∃ j, Sum.inl (src z) ∈ D j ∧ Sum.inl (dst z) ∈ D j) ∧ label h p z = 0}

theorem constant {x y : M ⊕ E} {a : ZMod 2} {S : Set (M ⊕ E)} {d : ℕ}
    (attached : Attached T h p D r) (sub : ∀ i, D i ⊆ W) {u : Bits M}
    (same : ∀ z : LinkAt T r W, z ∈ internal D h p → u (src z) = u (dst z))
    (path : Trip (net T h p 0) 0 x y a S d) (part : S ⊆ D j) :
    u (base r x) = u (base r y) := by
  induction path with
  | nil => rfl
  | @step x t y b a S d edge _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp part
    apply Eq.trans _ (ih rest)
    by_cases eq : base r x = base r t
    · rw [eq]
    have ht := rest tail.left
    obtain ⟨z,val,ends⟩ := wire attached sub hx ht edge eq
    have ax := inside attached hx
    have at' := inside attached ht
    rcases ends with ⟨left,right⟩ | ⟨left,right⟩
    · have he := same z ⟨⟨j,left.symm ▸ ax,right.symm ▸ at'⟩,val⟩
      rwa [left,right] at he
    have he := same z ⟨⟨j,left.symm ▸ at',right.symm ▸ ax⟩,val⟩
    rw [left,right] at he
    exact he.symm

theorem crossing {l : I} (data : Branches T Γ h p D) (attached : Attached T h p D r)
    (sub : ∀ i, D i ⊆ W) (ne : j ≠ l) (γ : ↥Γ) :
    ∃ z : LinkAt T r W, label h p z = γ.val ∧
      ((Sum.inl (src z) ∈ D j ∧ Sum.inl (dst z) ∈ D l) ∨
       (Sum.inl (src z) ∈ D l ∧ Sum.inl (dst z) ∈ D j)) := by
  obtain ⟨x,hx,y,hy,edge⟩ := data.all _ _ ne γ.val γ.property
  have ax := inside attached hx
  have ay := inside attached hy
  have diff : base r x ≠ base r y := fun eq ↦ Set.disjoint_left.mp (data.apart ne) ax (eq ▸ ay)
  obtain ⟨z,val,ends⟩ := wire attached sub hx hy edge diff
  refine ⟨z,val,?_⟩
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩ <;> rw [left,right]
  · exact .inl ⟨ax,ay⟩
  exact .inr ⟨ay,ax⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

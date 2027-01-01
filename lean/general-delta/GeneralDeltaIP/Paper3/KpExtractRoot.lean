import GeneralDeltaIP.Paper3.KpExtractSelect
import GeneralDeltaIP.CliqueForest.Results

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


structure Branches (T : E → Set M) (Γ : Space (Fin k)) (h : E → M → Word k)
    (p : M ⊕ E → Word k) (D : I → Set (M ⊕ E)) : Prop where
  active : ∀ i, (D i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (D i) (D j))
  conn : ∀ i, Signed.Connected (net T h p 0) (D i)
  all : ∀ i j, i ≠ j → ∀ γ ∈ Γ, Joins (net T h p γ) (D i) (D j) 0

def Attached (T : E → Set M) (h : E → M → Word k) (p : M ⊕ E → Word k)
    (D : I → Set (M ⊕ E)) (r : E → M) :=
  ∀ i j, Sum.inr i ∈ D j → Sum.inl (r i) ∈ D j ∧ (net T h p 0).adj (.inr i) (.inl (r i)) 0

theorem Branches.reindex (data : Branches T Γ h p D) (e : H ↪ I) :
    Branches T Γ h p (D ∘ e) :=
  ⟨fun _ ↦ data.active _,fun _ _ ne ↦ data.apart (e.injective.ne ne),
     fun _ ↦ data.conn _,fun _ _ ne ↦ data.all _ _ (e.injective.ne ne)⟩

theorem Branches.neighbor [Fintype I] [Fintype M] (data : Branches T Γ h p D)
    (many : 5 ≤ Fintype.card I) (small : ∀ i, (T i).ncard ≤ 3) (hi : Sum.inr i ∈ D j) :
    ∃ x ∈ T i, Sum.inl x ∈ D j ∧ (net T h p 0).adj (.inr i) (.inl x) 0 := by
  have other : ∃ y ∈ D j, Sum.inr i ≠ y := by
    by_contra! only
    have one (a : {a // a ≠ j}) : ∃ v : T i, Sum.inl v.val ∈ D a.val := by
      obtain ⟨x,hx,y,hy,e⟩ := data.all j a.val a.property.symm 0 Γ.zero_mem
      rw [← only x hx] at e
      cases y with
      | inl v => exact ⟨⟨v,e.1⟩,hy⟩
      | inr => exact False.elim e
    choose v hv using one
    have inj : Injective v := by
      intro a b eq
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (data.apart ne) (hv a)
        (show Sum.inl (v a).val ∈ D b.val by rw [eq]; exact hv b)
    have le := Fintype.card_le_of_injective v inj
    rw [Fintype.card_subtype_compl (fun a ↦ a = j),Fintype.card_subtype_eq,
      ← (show Nat.card ↥(T i) = Fintype.card ↥(T i) from Nat.card_eq_fintype_card),Nat.card_coe_set_eq] at le
    have := small i
    omega
  obtain ⟨y,hy,ne⟩ := other
  obtain ⟨b,S,sub,path⟩ := data.conn j _ hi _ hy
  unfold Signed.Path at path
  generalize (0 : ℕ) = d at path
  cases path with
  | nil => exact (ne rfl).elim
  | @step _ z _ _ _ _ _ e _ tail =>
    cases z with
    | inl v => exact ⟨v,e.1,sub (Set.mem_insert_of_mem _ tail.left),
        e.2.1 ▸ e⟩
    | inr => exact False.elim e

theorem Branches.root [Fintype I] [Fintype M] (data : Branches T Γ h p D)
    (many : 5 ≤ Fintype.card I) (small : ∀ i, (T i).ncard ≤ 3) :
    ∃ r, RootChoice T r ∧ Attached T h p D r := by
  have live : Nonempty M := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    obtain ⟨x|i,hx⟩ := data.active j
    · exact ⟨x⟩
    obtain ⟨v,_⟩ := data.neighbor many small hx
    exact ⟨v⟩
  have one (i) : ∃ x, ((T i).Nonempty → x ∈ T i) ∧
      ∀ j, Sum.inr i ∈ D j → Sum.inl x ∈ D j ∧ (net T h p 0).adj (.inr i) (.inl x) 0 := by
    by_cases used : ∃ j, Sum.inr i ∈ D j
    · obtain ⟨j,hj⟩ := used
      obtain ⟨x,hx,mem,edge⟩ := data.neighbor many small hj
      refine ⟨x,fun _ ↦ hx,fun l hl ↦ ⟨?_,edge⟩⟩
      have eq : j = l := by_contra fun ne ↦ Set.disjoint_left.mp (data.apart ne) hj hl
      exact eq ▸ mem
    by_cases good : (T i).Nonempty
    · obtain ⟨x,hx⟩ := good
      exact ⟨x,fun _ ↦ hx,fun j hj ↦ (used ⟨j,hj⟩).elim⟩
    exact ⟨Classical.choice live,fun non ↦ (good non).elim,fun j hj ↦ (used ⟨j,hj⟩).elim⟩
  choose r roots attached using one
  exact ⟨r,roots,attached⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

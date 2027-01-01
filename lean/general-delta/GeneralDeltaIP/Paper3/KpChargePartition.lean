import GeneralDeltaIP.Paper3.KpChargeInduced
import GeneralDeltaIP.GroupLaws.Basic

/-!
# Collapsing a spanning partition of the robust body
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


open Signed Routing

variable {V I H : Type} {G : Net V} {S : Set V} {P : I → Set V} {r : V → I}

/-- A complete model partitioning precisely S. The owner function is
total, and only its values on S are used. -/
structure Partition (G : Net V) (S : Set V) (P : I → Set V) (r : V → I) : Prop where
  full : Full G P
  inside : ∀ i, P i ⊆ S
  owner : ∀ x ∈ S, x ∈ P (r x)
  branch : ∀ i, ∀ x ∈ P i, r x = i

theorem partition [Nonempty I] (full : Full G P) (cover : (⋃ i, P i) = S) :
    ∃ r, Partition G S P r := by
  have all (x) (hx : x ∈ S) : ∃ i, x ∈ P i := Set.mem_iUnion.mp (cover.symm ▸ hx)
  choose! r hit using all
  have sub (i) : P i ⊆ S := by rw [← cover]; exact Set.subset_iUnion P i
  refine ⟨r,full,sub,hit,?_⟩
  exact fun i x hx ↦ by_contra fun ne ↦
    Set.disjoint_left.mp (full.2.1 ne) (hit x (sub i hx)) hx

variable [Fintype V] [Fintype I]

omit [Fintype I] in
theorem collapse_sum (part : Partition G S P r) (w : Bits V) (sub : support w ⊆ S) (i) :
    collapse r w i = ∑ x ∈ (P i).toFinset, w x := by
  rw [collapse_apply]
  symm
  apply Finset.sum_subset
  · intro x hx
    exact Set.mem_toFinset.mpr (part.branch i x (Set.mem_toFinset.mp hx))
  intro x hx miss
  by_contra nz
  have eq : r x = i := Set.mem_toFinset.mp hx
  exact miss (Set.mem_toFinset.mpr (eq ▸ part.owner x (sub nz)))

theorem collapse_dot (r : V → I) (w : Bits V) (v : Bits I) :
    collapse r w ⬝ᵥ v = w ⬝ᵥ (v ∘ r) := by
  have eq : ∑ x, w x • (Pi.single x 1 : Bits V) = w := by
    ext a
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← eq,map_sum,sum_dotProduct]
  simp only [map_smul,collapse_single,smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul]
  rfl

omit [Fintype I] in
theorem subtype_sum (D : Set S) (w : Bits V) :
    ∑ v ∈ D.toFinset, w v.val = ∑ v ∈ (Subtype.val '' D).toFinset, w v := by
  apply Finset.sum_bij (fun x _ ↦ x.val)
  · exact fun x hx ↦ Set.mem_toFinset.mpr ⟨x,Set.mem_toFinset.mp hx,rfl⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Set.mem_toFinset.mp hy
    exact ⟨x,Set.mem_toFinset.mpr hx,rfl⟩
  exact fun _ _ ↦ rfl

theorem partition_bound (q : ℕ) : ∃ N : ℕ,
    ∀ {V I H : Type} [Fintype V] [Fintype I] [Fintype H]
    (G : Net V) (S : Set V) (L : I → Set V) (w : H → Bits V),
    Full G L → N ≤ Fintype.card I → Robust G S → Leaves G S → (∀ i, L i ⊆ S) →
    Fintype.card H ≤ 2^q → (∀ h, support (w h) ⊆ S) →
    (∀ h, ¬Low G L (support (w h)) N) →
    ∃ m, 2*q+5 ≤ m ∧ ∃ (P : Fin m → Set V) (r : V → Fin m),
      Partition G S P r ∧ ∀ h, 4*q < wt (collapse r (w h)) := by
  obtain ⟨N,route⟩ := Toggle.route q
  refine ⟨N,?_⟩
  intro V I H _ _ _ G S L w full size rob leaves kept count sub high
  obtain ⟨conn,cut⟩ := induced_robust rob
  obtain ⟨m,large,D,hD,cover,odd⟩ := route (induced G S) (trim S L) (fun h v ↦ w h v.val)
    (induced_full full kept) size conn cut count
    (fun h low ↦ high h (low_induced leaves kept (sub h) low))
  obtain ⟨model,cov⟩ := restore_full hD cover
  let _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨r,part⟩ := partition model cov
  refine ⟨m,large,_,r,part,?_⟩
  intro h
  have eq : support (collapse r (w h)) =
      {j | ∑ v ∈ (D j).toFinset, w h v.val ≠ 0} := by
    ext j
    change (collapse r (w h) j ≠ 0) ↔ _
    rw [collapse_sum part _ (sub h),Set.mem_ofPred_eq,subtype_sum]
    have eq' : (restore S D j).toFinset = (Subtype.val '' D j).toFinset := by
      ext v
      rw [Set.mem_toFinset,Set.mem_toFinset]
      rfl
    rw [eq']
  rw [wt,eq]
  exact odd h

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3

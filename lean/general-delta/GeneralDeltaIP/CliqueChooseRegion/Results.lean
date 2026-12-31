import GeneralDeltaChallenges.CliqueChooseRegion
import GeneralDeltaIP.SignedShared.Results
import GeneralDeltaIP.CliqueDropCenters.Results
import GeneralDeltaIP.CliqueKeep.Results

/-! # Choosing a common balanced region by deleting ordinary vertices -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Signed

namespace RegionSelection

variable {M C : Type} {T : C → Set M} {R Y : Set M} {S : Set (M ⊕ C)}
  {x y : M ⊕ C} {w : Cost (M ⊕ C)} {a : ZMod 2} {d : ℕ}

theorem keep (sub : ∀ i, T i ⊆ R) (adj : (stars T).adj x y a)
    (hy : y ∈ retained (Y ∩ R)) : y ∈ retained Y := by
  rintro ⟨v,hv,rfl⟩
  cases x with
  | inl => exact False.elim adj
  | inr i => exact hy ⟨v,⟨hv,sub i adj.1⟩,rfl⟩

/-- Returning isolated ordinary vertices cannot extend a path from the region. -/
theorem restore (sub : ∀ i, T i ⊆ R) (path : Trip (stars T) w x y a S d)
    (start : x ∈ retained Y) (safe : S ⊆ retained (Y ∩ R)) : S ⊆ retained Y := by
  induction path with
  | nil => exact Set.singleton_subset_iff.mpr start
  | step edge _ tail ih =>
    have rest := (Set.insert_subset_iff.mp safe).2
    exact Set.insert_subset start (ih (keep sub edge (rest tail.left)) rest)

end RegionSelection

theorem chooseRegion : ChooseRegion := by
  intro k t s pos
  obtain ⟨n,select⟩ := shared k t (s + 3*(k*(8*t))) pos
  refine ⟨n+5,by omega,?_⟩
  intro M C _ _ T R H L small sub parallel full no
  let e := Fin.castLEEmb (Nat.le_add_right n 5)
  have part : Full (stars T) (L ∘ e) :=
    ⟨fun i ↦ full.1 _,fun _ _ ne ↦ full.2.1 (e.injective.ne ne),fun i ↦ full.2.2.1 _,
      fun _ _ ne ↦ full.2.2.2 _ _ (e.injective.ne ne)⟩
  obtain ⟨X,cost,B,inside,closed,balanced,many⟩ := select _ H _ parallel part no
  obtain ⟨Y,size,trim⟩ := dropCenters T X B small inside closed
  have bound := size.trans (Nat.mul_le_mul_left 3 cost)
  have removed : (retained (C := C) Y)ᶜ.ncard ≤ 3*(k*(8*t)) := by
    rw [retained,compl_compl]
    exact le_trans Set.ncard_image_le bound
  have enough : s + (retained (C := C) Y)ᶜ.ncard ≤ {i | (L i ∩ B).Nonempty}.ncard :=
    (Nat.add_le_add_left removed _).trans (many.trans
      (Set.ncard_le_ncard_of_injOn e (fun _ h ↦ h) e.injective.injOn))
  obtain ⟨a,safe,model⟩ := keepBranches _ L _ B full trim enough
  have larger : retained (C := C) Y ⊆ retained (Y ∩ R) :=
    fun _ hx ⟨v,hv,eq⟩ ↦ hx ⟨v,hv.1,eq⟩
  refine ⟨Y ∩ R,B ∩ retained Y,a,Set.inter_subset_right,
    (Set.ncard_le_ncard Set.inter_subset_left).trans bound,Set.inter_subset_right.trans larger,
    ?_,?_,fun i ↦ (safe i).trans larger,model⟩
  · intro x hx y hy b S path keep
    exact trim x hx y hy b S path (RegionSelection.restore sub path hx.2 keep)
  intro β
  obtain ⟨p,bal⟩ := balanced β
  exact ⟨p,fun u hu v hv ↦ bal u hu.1 v hv.1⟩

end GroupOptimization.GeneralDeltaIP.Clique

import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.WalkLabels

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {U : Region V E} {I O A B : Finset V} {g : E → G} {t k : ℕ}
  {K : AddSubgroup G}

def Hard (D : GainMultidigraph V E G) (U : Region V E) (g : E → G) (K : AddSubgroup G) :=
  ∀ H : AddSubgroup G, H ≤ K →
    (∃ p : V → G, ∀ e ∈ U.edges, g e + p (D.tail e) - p (D.head e) ∈ H) → K ≤ H

def periods (S : Finset G) : AddSubgroup G where
  carrier := {a | ∀ y, y ∈ S ↔ y + a ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb y
    rw [← add_assoc]
    exact (ha y).trans (hb _)
  neg_mem' := by
    intro a ha y
    simpa using (ha (y + -a)).symm

theorem translate {S T : Finset G} {a : G} (sub : ∀ x ∈ S, x + a ∈ T) :
    S.card ≤ T.card ∧ (T.card ≤ S.card → ∀ x, x ∈ S ↔ x + a ∈ T) := by
  let f := fun x ↦ x + a
  have le : S.image f ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact sub x hx
  have inj : Function.Injective f := fun _ _ he ↦ add_right_cancel he
  have he := card_image_of_injective S inj
  refine ⟨he ▸ card_le_card le,fun h x ↦ ⟨sub x,fun hx ↦ ?_⟩⟩
  have eq := eq_of_subset_of_card_le le (he.symm ▸ h)
  rw [← eq] at hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  exact inj he ▸ hy

def Pick (A I : Finset V) (t : ℕ) := A ⊆ I ∧ A.card = t

variable [Fintype V] [Fintype G]

/- A stage with no increase in the cardinalities forces every translated
gain set to contain a full coset of the subgroup. -/
set_option maxHeartbeats 700000 in
theorem stable (link : Complete D U I O) (valid : U.Subgraph D) (reach : Access D U I O)
    (hard : Hard D U g K) (ht : 0 < t) (hi : t < I.card) (ho : t < O.card)
    (L R : Finset V → Finset G) (pos : 0 < k)
    (low : ∀ A, Pick A I t → k ≤ (L A).card)
    (high : ∀ B, Pick B O t → (R B).card ≤ k)
    (inK : ∀ A, Pick A I t → ∀ y ∈ L A, y ∈ K)
    (next : ∀ A, Pick A I t → ∀ B, Pick B O t →
      ∀ x, Route D U g A B x → ∀ y ∈ L A, y + x ∈ R B) : Fintype.card K ≤ k := by
  obtain ⟨A₀,hA⟩ : ∃ A, Pick A I t := exists_subset_card_eq hi.le
  obtain ⟨B₀,hB⟩ : ∃ B, Pick B O t := exists_subset_card_eq ho.le
  have step (A) (a : Pick A I t) (B) (b : Pick B O t) (x) (hx : Route D U g A B x) (y) :
      y ∈ L A ↔ y + x ∈ R B :=
    (translate (next _ a _ b x hx)).2 ((high _ b).trans (low _ a)) y
  choose u hu using fun A : {A // Pick A I t} ↦
    link.can g A.2.1 hB.1 (A.2.2.trans hB.2.symm)
  choose v hv using fun B : {B // Pick B O t} ↦
    link.can g hA.1 B.2.1 (hA.2.trans B.2.2.symm)
  let H := periods (L A₀)
  let π := QuotientAddGroup.mk' H
  let z := u ⟨A₀,hA⟩
  have flat : Flat D U I O g π t := by
    intro X hx _ Y hy _
    refine ⟨fun A ↦ if h : Pick A I t then π (u ⟨A,h⟩) - π z else 0,
      fun B ↦ if h : Pick B O t then π (v ⟨B,h⟩) else 0,?_⟩
    intro A ax ac B by' bc x h
    have a : Pick A I t := ⟨ax.trans hx,ac⟩
    have b : Pick B O t := ⟨by'.trans hy,bc⟩
    let i := u ⟨A,a⟩
    let j := v ⟨B,b⟩
    have mem : z - i + x - j ∈ H := by
      intro y
      calc
        y ∈ L A₀ ↔ y + z ∈ R B₀ := step _ hA _ hB _ (hu ⟨A₀,hA⟩) _
        _ ↔ y + z - i ∈ L A := by
          rw [step _ a _ hB i (hu ⟨A,a⟩),sub_add_cancel]
        _ ↔ y + z - i + x ∈ R B := step _ a _ b _ h _
        _ ↔ y + (z - i + x - j) ∈ L A₀ := by
          rw [step _ hA _ b j (hv ⟨B,b⟩),show y + (z - i + x - j) + j = y + z - i + x by abel]
    have eq : π (z-i+x-j) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr mem
    rw [map_sub,map_add,map_sub] at eq
    simp only [dite_eq_left a,dite_eq_left b]
    change π x = π i - π z + π j
    calc
      _ = (π z - π i + π x - π j) + (π i - π z + π j) := by abel
      _ = _ := by rw [eq,zero_add]
  obtain ⟨p,hp⟩ := potential (flat.down link hi ho ht) (flat.down link hi ho (Nat.zero_le _))
    link (by omega) (by omega) valid reach
  choose φ hφ using fun a ↦ QuotientAddGroup.mk'_surjective H (p a)
  obtain ⟨y,hy⟩ := card_pos.mp (pos.trans_le (low _ hA))
  have le : H ≤ K := by
    intro x hx
    have hxy := inK _ hA _ ((hx y).mp hy)
    simpa using K.sub_mem hxy (inK _ hA _ hy)
  have rev := hard H le ⟨φ,fun e he ↦ by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π _ = 0
    rw [map_sub,map_add,hp e he,show π (φ _) = _ from hφ _,show π (φ _) = _ from hφ _]
    abel⟩
  have bound := Fintype.card_le_of_injective
    (fun a : K ↦ (⟨y + a.val,((rev a.property) y).mp hy⟩ : ↥(L A₀)))
    (fun _ _ he ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val he)))
  rw [Fintype.card_coe] at bound
  exact bound.trans ((translate (next _ hA _ hB z (hu ⟨A₀,hA⟩))).1.trans (high _ hB))

end GroupOptimization.GroupConstrainedIP.Routing

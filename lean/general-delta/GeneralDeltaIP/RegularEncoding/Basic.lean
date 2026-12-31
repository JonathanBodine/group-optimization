import GeneralDeltaChallenges.RegularEncoding
import GeneralDeltaIP.RegularShoreCode.Results
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.Sum.Regular

/-! # The spaces represented by the compression matrices -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open BinaryCode Binary RelationMatrix Replication
open scoped Classical

variable {n p : ℕ}

theorem RelationMatrix.space_transform (A : Mat n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2)) :
    space (transform A f) = (space A).map f := by
  rw [transform,(sweep _).2,space,space,Submodule.map_span,← Set.range_comp]
  rfl

theorem forward_ok : Forward := fun A S F ↦ space_transform A (send S F)

theorem RelationMatrix.space_domain (A : Mat n) (S : Finset (Fin n)) :
    space (domainRows A S) = allowedWords (space A) S := by
  rw [domainRows,combine_ok,(shoreMatrices _ _).1,(shoreMatrices _ _).1]
  ext x
  rw [Submodule.mem_sup,allowedWords,Submodule.mem_comap]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,_,rfl⟩ := mem_upper.mp hb
    have eq : keepOn S (a + PathCube.keep Sᶜ u) = a := by
      have zero := (shores (space A) S).1 a ha
      funext j
      change PathCube.keep S (a + PathCube.keep Sᶜ u) j = a j
      by_cases hj : j ∈ S
      · simp [PathCube.keep,hj]
      simp [PathCube.keep,hj,zero j hj]
    exact eq.symm ▸ ha
  intro hx
  have one : x ∈ space (1 : Mat n) := (mem_space_iff _ _).mpr ⟨x,Matrix.vecMul_one _⟩
  refine ⟨_,hx,_,mem_upper.mpr ⟨x,one,rfl⟩,?_⟩
  change PathCube.keep S x + PathCube.keep Sᶜ x = x
  funext j
  by_cases hj : j ∈ S <;> simp [PathCube.keep,hj]

theorem graphLink_ok : GraphLink := by
  intro n p A S F x y
  rw [link,graphLink,space_transform,space_domain,Submodule.mem_map]
  constructor
  · rintro ⟨u,hu,eq⟩
    change Fin.append u (send S F u) = Fin.append x y at eq
    have first : u = x := funext fun j ↦ by
      simpa using congrFun eq (j.castAdd (Sᶜ.card+p))
    subst u
    exact ⟨hu,funext fun j ↦ by simpa using congrFun eq (j.natAdd n)⟩
  rintro ⟨hx,rfl⟩
  exact ⟨_,hx,rfl⟩

private theorem dropZeros (U : Space n) (S : Finset (Fin n)) (F : Box n p) :
    ∃ f : (↥S ⊕ Fin p) → Fin (n+p),
      copies (U.map (pairMaps (keepOn S) (signal S F))) f =
        U.map (marking S (portsMap S F)) := by
  let f : (↥S ⊕ Fin p) → Fin (n+p) :=
    Sum.elim (fun i : ↥S ↦ i.val.castAdd p) (Fin.natAdd n)
  refine ⟨f,?_⟩
  rw [copies,← Submodule.map_comp]
  apply congrArg (Submodule.map · U)
  apply LinearMap.ext
  intro x
  funext j
  change Fin.append (PathCube.keep S x) (signal S F x) (f j) =
    Sum.elim (fun i : ↥S ↦ x i.val) (fun i ↦ signal S F x i) j
  cases j with
  | inl i => exact (Fin.append_left ..).trans (ite_eq_left i.property)
  | inr i => exact Fin.append_right ..

private theorem addZeros (U : Space n) (S : Finset (Fin n)) (F : Box n p) :
    ∃ f : Fin (n+p) → ((↥S ⊕ Fin p) ⊕ Unit),
      copies (directSum (U.map (marking S (portsMap S F))) ⊥) f =
        U.map (pairMaps (keepOn S) (signal S F)) := by
  let f : Fin (n+p) → ((↥S ⊕ Fin p) ⊕ Unit) := Fin.append
    (fun i : Fin n ↦ if h : i ∈ S then Sum.inl (Sum.inl ⟨i,h⟩) else Sum.inr ())
    (fun j : Fin p ↦ Sum.inl (Sum.inr j))
  have readEq (v : ((↥S ⊕ Fin p) ⊕ Unit) → ZMod 2) (x : Fin n → ZMod 2)
      (hx : marking S (portsMap S F) x = v ∘ Sum.inl) (hz : v (.inr ()) = 0) :
      read (ZMod 2) f v = pairMaps (keepOn S) (signal S F) x := by
    funext j
    change v (f j) = Fin.append (PathCube.keep S x) (signal S F x) j
    cases j using Fin.addCases with
    | left i =>
      simp only [f,Fin.append_left]
      by_cases h : i ∈ S
      · rw [dite_eq_left h]
        exact (congrFun hx (.inl ⟨i,h⟩)).symm.trans (ite_eq_left h).symm
      rw [dite_eq_right h]
      exact hz.trans (ite_eq_right h).symm
    | right i =>
      simp only [f,Fin.append_right]
      exact (congrFun hx (.inr i)).symm
  refine ⟨f,?_⟩
  ext y
  rw [mem_copies]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨⟨x,hu,hx⟩,hz⟩ := mem_directSum.mp hv
    rw [Submodule.mem_bot] at hz
    exact ⟨x,hu,(readEq v x hx (congrFun hz ())).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨Sum.elim (marking S (portsMap S F) x) 0,
    mem_directSum.mpr ⟨⟨x,hx,rfl⟩,(⊥ : Submodule (ZMod 2) (Unit → ZMod 2)).zero_mem⟩,
    readEq _ x rfl rfl⟩

theorem extended_ok : Extended := by
  intro n p A S F
  rw [extended,space_transform]
  constructor
  · intro h
    obtain ⟨f,eq⟩ := dropZeros (space A) S F
    rw [← eq]
    exact regular f h
  intro h
  obtain ⟨f,eq⟩ := addZeros (space A) S F
  rw [← eq]
  exact regular f (h.directSum regular_bot)

end GroupOptimization.GeneralDeltaIP.RecoverRegular

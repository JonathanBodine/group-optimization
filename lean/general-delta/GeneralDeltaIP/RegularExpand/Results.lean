import GeneralDeltaChallenges.RegularExpand
import GeneralDeltaIP.RegularShore.Results
import GeneralDeltaIP.Port.Weak

/-! # Reading the original labels after matching boundary ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary Replication Matrix
open scoped Classical

variable {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p}
    {R : Space (Sᶜ.card+p)}

private theorem relation {F : Box n 3} (ports : Ports U S F)
    (x : Fin n → ZMod 2) (hx : x ∈ U) :
    signal S F x 2 = signal S F x 0 + signal S F x 1 :=
  ((ports.image (signal S F x)).mp ⟨keepOn S x,mem_upper.mpr ⟨x,hx,rfl⟩,rfl⟩) rfl

private theorem triangle {F : Box n 3} (ports : Ports U S F) :
    Triangle (U.map (marking S (portsMap S F))) Sum.inr := by
  refine ⟨Sum.inr_injective,?_⟩
  intro x y z
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl,rfl,rfl⟩
    exact relation ports w hw
  intro h
  have hp : parity ![x,y,z] := by
    intro h3
    exact h
  obtain ⟨v,hv,eq⟩ := (ports.image ![x,y,z]).mpr hp
  obtain ⟨w,hw,rfl⟩ := mem_upper.mp hv
  refine ⟨_,⟨w,hw,rfl⟩,congrFun eq 0,congrFun eq 1,congrFun eq 2⟩

private theorem joined (low : order U S ≤ 2) (ports : Ports U S F)
    (left : Regular (U.map (marking S (portsMap S F)))) (right : Regular R)
    (cov : Covers 3 (U.map (send S F)) R) :
    Regular (matching (U.map (marking S (portsMap S F))) R Sum.inr (Fin.natAdd Sᶜ.card)) := by
  have count : p = 0 ∨ p = 1 ∨ p = 3 := by
    rw [ports.count]
    interval_cases order U S <;> decide
  rcases count with rfl | rfl | rfl
  · convert left.directSum right using 1
    ext x
    simp [mem_matching]
  · convert left.matching_edge right (Sum.inr 0) (Fin.natAdd Sᶜ.card 0) using 1
    ext x
    simp [mem_matching,Fin.forall_fin_one]
  apply left.matching_triangle_of_covers right cov (triangle ports)
  rintro _ ⟨x,hx,rfl⟩
  simpa only [send,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right] using relation ports x hx

private def label (S : Finset (Fin n)) (p : ℕ) (i : Fin n) :
    (↥S ⊕ Fin p) ⊕ Fin (Sᶜ.card+p) :=
  if h : i ∈ S then .inl (.inl ⟨i,h⟩)
  else .inr (((Sᶜ.orderIsoOfFin rfl).symm ⟨i,Finset.mem_compl.mpr h⟩).castAdd p)

private theorem label_left (i : ↥S) :
    label S p i = .inl (.inl i) := dite_eq_left i.property

private theorem label_right (i : Fin Sᶜ.card) :
    label S p (Sᶜ.orderEmbOfFin rfl i) = .inr (i.castAdd p) := by
  let e := Sᶜ.orderIsoOfFin rfl
  change label S p (e i).val = _
  rw [label,dite_eq_right (Finset.mem_compl.mp (e i).property)]
  exact congrArg (fun k : Fin Sᶜ.card ↦ Sum.inr (k.castAdd p)) (e.symm_apply_apply i)

private theorem readJoined (U : Space n) (S : Finset (Fin n)) (F : Box n p)
    (R : Space (Sᶜ.card+p)) :
    expand U S F R = copies
      (matching (U.map (marking S (portsMap S F))) R Sum.inr (Fin.natAdd Sᶜ.card)) (label S p) := by
  ext x
  rw [mem_copies]
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_upper.mp (show keepOn S x ∈ upper U S from hx.1)
    have sig : signal S F y = signal S F x :=
      congrArg F.vecMulLinear eq.symm
    refine ⟨Sum.elim (marking S (portsMap S F) y) (send S F x),
      mem_matching_elim.mpr ⟨⟨y,hy,rfl⟩,hx.2,?_⟩,?_⟩
    · intro j
      change signal S F y j = Fin.append _ _ (Fin.natAdd _ j)
      rw [Fin.append_right,sig]
    funext i
    rw [read_apply]
    by_cases hi : i ∈ S
    · rw [label,dite_eq_left hi]
      change y i = x i
      simpa [keepOn,PathCube.keep,hi] using congrFun eq.symm i
    obtain ⟨j,hj⟩ := (Sᶜ.orderIsoOfFin rfl).surjective ⟨i,Finset.mem_compl.mpr hi⟩
    have e : Sᶜ.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
    rw [← e,label_right]
    exact Fin.append_left ..
  rintro ⟨v,hv,rfl⟩
  obtain ⟨pair,matchP⟩ := mem_matching.mp hv
  obtain ⟨⟨y,hy,eq⟩,right⟩ := mem_directSum.mp pair
  let z := read (ZMod 2) (label S p) v
  have kept : keepOn S z = keepOn S y := by
    funext i
    change (if i ∈ S then z i else 0) = (if i ∈ S then y i else 0)
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi,ite_eq_left hi]
      change v (label S p (⟨i,hi⟩ : ↥S)) = y i
      rw [label_left]
      exact (congrFun eq (.inl ⟨i,hi⟩)).symm
    rw [ite_eq_right hi,ite_eq_right hi]
  have sent : send S F z = v ∘ Sum.inr := by
    funext i
    change Fin.append (z ∘ Sᶜ.orderEmbOfFin rfl) (signal S F z) i = v (.inr i)
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left,Function.comp_apply]
      exact congrArg v (label_right j)
    rw [Fin.append_right,show signal S F z = signal S F y from congrArg F.vecMulLinear kept]
    exact (congrFun eq (.inr j)).trans (matchP j)
  refine ⟨mem_upper.mpr ⟨y,hy,kept⟩,?_⟩
  change send S F z ∈ R
  rwa [sent]

theorem expandRegular : ExpandRegular := by
  intro n p U S F R low ports left right cov
  rw [readJoined]
  exact Replication.regular _ (joined low ports left right cov)

end GroupOptimization.GeneralDeltaIP.RecoverRegular

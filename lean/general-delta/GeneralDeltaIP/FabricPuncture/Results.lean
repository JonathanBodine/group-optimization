import GeneralDeltaChallenges.FabricPlane
import GeneralDeltaIP.DeviceGrade.Results
import GeneralDeltaIP.Replication.Read

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Binary Replication
open PortChart (Bin Triple)

variable {E : Type}

private def shorten (a : Fin 3 → Option (Fin 3)) :
    (E ⊕ Fin 3 → Bin) →ₗ[Bin] (E ⊕ Fin 3 → Bin) where
  toFun x := Sum.elim (x ∘ Sum.inl) (select a (x ∘ Sum.inr))
  map_add' x y := by
    funext i
    cases i with
    | inl => rfl
    | inr j => cases h : a j <;> simp [select,h]
  map_smul' c x := by
    funext i
    cases i with
    | inl => rfl
    | inr j => cases h : a j <;> simp [select,h]

private theorem shorten_regular [Fintype E] {W : PortChart.Space (E ⊕ Fin 3)}
    (h : Regular W) (a : Fin 3 → Option (Fin 3)) : Regular (W.map (shorten a)) := by
  apply Device.copyBits _ _ h
  rintro (i|j)
  · exact .inr ⟨.inl i,fun _ _ ↦ rfl⟩
  cases e : a j with
  | none => exact .inl (fun _ _ ↦ by simp [shorten,select,e])
  | some l => exact .inr ⟨.inr l,fun _ _ ↦ by simp [shorten,select,e]⟩

theorem punctureOf (small : Shrink) : Puncture := by
  intro E _ U V W sub reg even proj fiber
  let T := (W ⊓ U.comap (read Bin Sum.inl)).map (read Bin Sum.inr)
  have ev : ∀ t ∈ T, PortChart.even t := by
    rintro _ ⟨w,⟨hw,_⟩,rfl⟩
    exact even w hw
  obtain ⟨a,ha⟩ := small T ev
  refine ⟨W.map (shorten a),shorten_regular reg a,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (ha _ (even _ hw)).1
  · intro z
    rw [proj]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨select a t,Sum.elim z t,ht,rfl⟩
    rintro ⟨t,w,hw,eq⟩
    refine ⟨w ∘ Sum.inr,?_⟩
    have same : Sum.elim z (w ∘ Sum.inr) = w := by
      funext i
      cases i with
      | inl j => exact (congrFun eq (.inl j)).symm
      | inr => rfl
    rwa [same]
  intro z
  constructor
  · intro hz
    obtain ⟨t,ht⟩ := (proj z).mp (sub hz)
    have ht' : t ∈ T := ⟨Sum.elim z t,⟨ht,hz⟩,rfl⟩
    refine ⟨Sum.elim z t,ht,?_⟩
    change Sum.elim z (select a t) = _
    rw [((ha _ (ev _ ht')).2).mpr ht']
  rintro ⟨w,hw,eq⟩
  have zero : select a (w ∘ Sum.inr) = 0 := funext fun i ↦ congrFun eq (.inr i)
  obtain ⟨y,⟨hy,hyU⟩,same⟩ := (ha _ (even _ hw)).2.mp zero
  have diff : Sum.elim (z - y ∘ Sum.inl) (0 : Triple) = w - y := by
    funext i
    cases i with
    | inl j => exact congrArg (fun v ↦ v - y (.inl j)) (congrFun eq (.inl j)).symm
    | inr j => exact (sub_eq_zero.mpr (congrFun same j).symm).symm
  have hz := fiber _ (diff.symm ▸ W.sub_mem hw hy)
  exact (sub_add_cancel z (y ∘ Sum.inl)) ▸ U.add_mem hz hyU

end GroupOptimization.GeneralDeltaIP.Fabric

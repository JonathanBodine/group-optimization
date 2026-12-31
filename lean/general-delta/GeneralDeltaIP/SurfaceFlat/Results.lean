import GeneralDeltaChallenges.SurfacePin

/-! # Detecting a pinned edge by a potential supported on its contracted vertex -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations Angular
open scoped Classical

variable {E V I J : Type} {a b : E → V} {g : V → V} {P : Set E}
    {p : I → V} {y : J → V}

private theorem offset (sep : separate g p y) (x : V) (w : Bits V) :
    ∃ t, ∀ v ∈ Set.range p ∪ Set.range y, g v = x → w v = t := by
  by_cases h : ∃ v ∈ Set.range p ∪ Set.range y, g v = x
  · obtain ⟨v,hv,eq⟩ := h
    exact ⟨w v,fun i hi e ↦ congrArg w (sep hi hv (e.trans eq.symm))⟩
  exact ⟨0,fun v hv e ↦ (h ⟨v,hv,e⟩).elim⟩

private theorem unit (pin : Identify a b P g) (ind : independent a b P)
    (sep : separate g p y) {x : V} {e : E}
    (touch : incident (g ∘ a) (g ∘ b) x e) :
    ∃ u : Bits V, u ∘ p = 0 ∧ u ∘ y = 0 ∧
      (∀ v, g v ≠ x → u v = 0) ∧
      ∀ i ∈ P, Clique.cuts a b u i = (Pi.single e 1 : Bits E) i := by
  obtain ⟨w,read⟩ := ind (Pi.single e 1)
  obtain ⟨t,agree⟩ := offset sep x w
  let u : Bits V := fun v ↦ if g v = x then w v + t else 0
  have zero (v) (hv : v ∈ Set.range p ∪ Set.range y) : u v = 0 := by
    by_cases h : g v = x
    · simp only [u,ite_eq_left h,agree v hv h,CharTwo.add_self_eq_zero]
    exact ite_eq_right h
  refine ⟨u,funext fun i ↦ zero _ (.inl (Set.mem_range_self i)),
    funext fun i ↦ zero _ (.inr (Set.mem_range_self i)),fun _ h ↦ ite_eq_right h,?_⟩
  intro i hi
  change u (a i) + u (b i) = _
  by_cases hit : g (a i) = x
  · have hit' := (pin.pin i hi).symm.trans hit
    simp only [u,ite_eq_left hit,ite_eq_left hit']
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    exact read i hi
  have miss : g (b i) ≠ x := fun h ↦ hit ((pin.pin i hi).trans h)
  have ne : i ≠ e := by
    rintro rfl
    exact touch.elim hit miss
  rw [Pi.single_eq_of_ne ne]
  simp only [u,ite_eq_right hit,ite_eq_right miss,zero_add]

theorem pinFlat : PinFlat := by
  intro E V F _ m n a b H p y c d q r data P g _ pin ind sep x f flat e he touch
  by_cases hp : e ∈ P
  · obtain ⟨u,outer,inner,off,read⟩ := unit pin ind sep touch
    have balance := (data.law (Clique.cuts c d f) (f ∘ q) (f ∘ r)).mpr
      ⟨f,0,0,fun _ _ ↦ rfl,fun _ ↦ add_zero _,fun _ ↦ add_zero _⟩ u
    rw [outer,inner,map_zero,map_zero,zero_dotProduct,zero_dotProduct,zero_add,add_zero,
      dotProduct,Finset.sum_eq_single_of_mem e (Finset.mem_univ _)] at balance
    · change H.indicator (Clique.cuts a b u) e * (f (c e) + f (d e)) = 0 at balance
      rw [Set.indicator_of_mem he,read e hp,Pi.single_eq_same,one_mul] at balance
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ balance
    intro i _ ne
    change H.indicator (Clique.cuts a b u) i * (f (c i) + f (d i)) = 0
    by_cases hi : i ∈ H
    · rw [Set.indicator_of_mem hi]
      by_cases h : i ∈ P
      · rw [read i h,Pi.single_eq_of_ne ne,zero_mul]
      by_cases hit : incident (g ∘ a) (g ∘ b) x i
      · rw [flat i ⟨hi,h⟩ hit,CharTwo.add_self_eq_zero,mul_zero]
      change (u (a i) + u (b i)) * _ = 0
      rw [off _ (fun eq ↦ hit (.inl eq)),off _ (fun eq ↦ hit (.inr eq)),zero_add,zero_mul]
    rw [Set.indicator_of_notMem hi,zero_mul]
  exact flat e ⟨he,hp⟩ touch

end GroupOptimization.GeneralDeltaIP.Surface

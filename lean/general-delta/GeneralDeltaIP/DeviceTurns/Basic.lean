import GeneralDeltaChallenges.DeviceTurns
import GeneralDeltaIP.DeviceRegular.Results

/-! # Local formulas for simultaneous triangle differences -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Function Finset Relations
open scoped Classical

variable {C E : Type} {r : C → Fin 3 → E} {J : Finset C} {i : C} {W : Space E}

theorem Apart.mono {K : Finset C} (apart : Apart r J) (sub : K ⊆ J) : Apart r K :=
  ⟨fun j hj ↦ apart.1 j (sub hj),fun j hj k hk ↦ apart.2 j (sub hj) k (sub hk)⟩

theorem turn_off (x : Bits E) (e : E) (out : ∀ i ∈ J, e ∉ Set.range (r i)) :
    turn r J x e = x e := by
  change x e + (∑ j ∈ J, parity (r j) x • shift (r j)) e = _
  simp only [Finset.sum_apply]
  rw [sum_eq_zero,add_zero]
  intro j hj
  rw [Pi.smul_apply,shift,Set.indicator_of_notMem (out j hj),smul_zero]

theorem Apart.turn_link (apart : Apart r J) (hi : i ∈ J) (x : Bits E) (j : Fin 3) :
    turn r J x (r i j) = x (r i j) + parity (r i) x := by
  change x (r i j) + (∑ k ∈ J, parity (r k) x • shift (r k)) (r i j) = _
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem i hi,Pi.smul_apply,shift_on,smul_eq_mul,mul_one]
  intro k hk ne
  have outside := Set.disjoint_left.mp (apart.2 _ hi _ hk ne.symm) (Set.mem_range_self j)
  rw [Pi.smul_apply,shift,Set.indicator_of_notMem outside,smul_zero]

theorem Apart.turn_even (apart : Apart r J) (W : Space E) : Even (W.map (turn r J)) r J := by
  rintro i hi _ ⟨x,_,rfl⟩
  unfold parity
  simp only [apart.turn_link hi]
  exact (by decide : ∀ a b c : ZMod 2,
    (a+(a+b+c))+(b+(a+b+c))+(c+(a+b+c)) = 0) _ _ _

theorem Apart.turn_shift (apart : Apart r (insert i J)) (hi : i ∉ J) :
    turn r J (shift (r i)) = shift (r i) := by
  change shift (r i) + ∑ j ∈ J, parity (r j) (shift (r i)) • shift (r j) = _
  rw [sum_eq_zero,add_zero]
  intro j hj
  have off (a) : shift (r i) (r j a) = 0 := by
    have dis := apart.2 _ (mem_insert_of_mem hj) _ (mem_insert_self i J)
      (show j ≠ i from fun eq ↦ hi (eq ▸ hj))
    exact Set.indicator_of_notMem (Set.disjoint_left.mp dis (Set.mem_range_self a)) _
  simp [parity,off]

theorem Apart.turn_insert (apart : Apart r (insert i J)) (hi : i ∉ J) :
    turn r (insert i J) = (omitOne (r i)).comp (turn r J) := by
  apply LinearMap.ext
  intro x
  have same (a) : turn r J x (r i a) = x (r i a) := by
    apply turn_off
    intro j hj
    have dis := apart.2 _ (mem_insert_self i J) _ (mem_insert_of_mem hj)
      (show i ≠ j from fun eq ↦ hi (eq ▸ hj))
    exact Set.disjoint_left.mp dis (Set.mem_range_self a)
  have eq : parity (r i) (turn r J x) = parity (r i) x := by simp [parity,same]
  change x + ∑ j ∈ insert i J, parity (r j) x • shift (r j) =
    turn r J x + parity (r i) (turn r J x) • shift (r i)
  rw [eq,sum_insert hi,add_comm (parity (r i) x • shift (r i)),← add_assoc]
  rfl

theorem Free.mem_turn (free : Free W r J) (x : Bits E) : turn r J x ∈ W ↔ x ∈ W := by
  have h : ∑ i ∈ J, parity (r i) x • shift (r i) ∈ W :=
    W.sum_mem (fun i hi ↦ W.smul_mem _ (free _ hi))
  change x + ∑ i ∈ J, parity (r i) x • shift (r i) ∈ W ↔ _
  exact ⟨fun hx ↦ by simpa only [add_sub_cancel_right] using W.sub_mem hx h,
    fun hx ↦ W.add_mem hx h⟩

theorem Free.comap_turn (free : Free W r J) : (W.map (turn r J)).comap (turn r J) = W := by
  ext x
  constructor
  · rintro ⟨y,hy,eq⟩
    exact (free.mem_turn x).mp (eq ▸ (free.mem_turn y).mpr hy)
  exact fun hx ↦ ⟨x,hx,rfl⟩

end GroupOptimization.GeneralDeltaIP.Device

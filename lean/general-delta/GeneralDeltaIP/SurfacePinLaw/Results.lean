import GeneralDeltaChallenges.SurfacePin
import GeneralDeltaIP.TransportPlug.Results

/-! # Extending a balance across contracted edges -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations PairRepair

variable {E V : Type} {a b : E → V} {P H : Set E}

private theorem word_zero (x : Bits V) :
    word a b P x = 0 ↔ ∀ e ∈ P, x (a e) = x (b e) := by
  constructor
  · intro eq e he
    have val : P.indicator (Clique.cuts a b x) e = 0 := congrFun eq e
    rw [Set.indicator_of_mem he] at val
    exact add_right_cancel (val.trans (CharTwo.add_self_eq_zero (x (b e))).symm)
  intro same
  funext e
  change P.indicator (Clique.cuts a b x) e = 0
  by_cases he : e ∈ P
  · rw [Set.indicator_of_mem he]
    change x (a e) + x (b e) = 0
    rw [same e he,CharTwo.add_self_eq_zero]
  exact Set.indicator_of_notMem he _

private theorem split_word [Fintype E] (sub : P ⊆ H) (x : Bits V)
    {w z c : Bits E} (rest : ∀ e ∈ H \ P, w e = z e) (pin : ∀ e ∈ P, w e = c e) :
    word a b H x ⬝ᵥ w = word a b P x ⬝ᵥ c + word a b (H \ P) x ⬝ᵥ z := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change H.indicator (Clique.cuts a b x) e * w e =
    P.indicator (Clique.cuts a b x) e * c e +
      (H \ P).indicator (Clique.cuts a b x) e * z e
  by_cases hp : e ∈ P
  · simp [hp,sub hp,pin e hp]
  by_cases he : e ∈ H
  · simp [hp,he,rest e ⟨he,hp⟩]
  simp [he,hp]

theorem pinLaw : PinLaw := by
  classical
  intro E V _ m n a b H P p y g sub idn z s t
  constructor
  · intro bal
    let f : Bits V →ₗ[ZMod 2] ZMod 2 :=
      (dotProductBilin (ZMod 2) (ZMod 2) z).comp (word a b (H \ P)) +
        ((dotProductBilin (ZMod 2) (ZMod 2) s).comp
          ((cyclic m).comp (Replication.read (ZMod 2) p)) +
        (dotProductBilin (ZMod 2) (ZMod 2) t).comp
          ((cyclic n).comp (Replication.read (ZMod 2) y)))
    have eval (x : Bits V) : f x = word a b (H \ P) x ⬝ᵥ z +
        (cyclic m (x ∘ p) ⬝ᵥ s + cyclic n (x ∘ y) ⬝ᵥ t) := by
      rw [dotProduct_comm _ z,dotProduct_comm _ s,dotProduct_comm _ t]
      rfl
    have kill : ∀ x ∈ (⊤ : Space V), word a b P x = 0 → f x = 0 := by
      intro x _ hx
      have eq : f (x ∘ g) = 0 := by
        rw [eval]
        exact bal x
      rwa [idn.preserve x ((word_zero x).mp hx)] at eq
    obtain ⟨c,hc⟩ := Transport.descendDot ⊤ (word a b P) f kill
    let w : Bits E := fun e ↦ if e ∈ P then c e else z e
    have rest : ∀ e ∈ H \ P, w e = z e := fun e he ↦ ite_eq_right he.2
    have pin : ∀ e ∈ P, w e = c e := fun e he ↦ ite_eq_left he
    refine ⟨w,?_,rest⟩
    intro x
    rw [split_word sub x rest pin,add_assoc,← eval,← hc x Submodule.mem_top,
      CharTwo.add_self_eq_zero]
  rintro ⟨w,bal,rest⟩ x
  have zero : word a b P (x ∘ g) = 0 :=
    (word_zero _).mpr fun e he ↦ congrArg x (idn.pin e he)
  have eq := bal (x ∘ g)
  rw [split_word sub _ rest (c := w) (fun _ _ ↦ rfl),zero,zero_dotProduct,zero_add] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.Surface

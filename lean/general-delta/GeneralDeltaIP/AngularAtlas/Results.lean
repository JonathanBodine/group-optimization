import GeneralDeltaChallenges.AngularAtlas
import GeneralDeltaIP.TransportSphere.Results
import GeneralDeltaIP.TransportPlug.Results
import GeneralDeltaIP.RepairCycle.Results

/-! # Opening and closing a boundary step by face potentials -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open Relations Matrix Binary WallGraph PairRepair Transport

variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ}
    {a b : E → V} {p : Fin (m+1) → V} {y : Fin (n+1) → V} {c d : E → F}
    {q : Fin (m+1) → F} {r : Fin (n+1) → F}

private theorem face_test (atlas : Atlas a b p y c d q r) (i : Fin (m+1))
    (z : Bits E) (w : Bits (Fin (n+1))) :
    Sum.elim z (Sum.elim (Pi.single i 1) w) ∈ graph (faces c (Sum.elim q r)) (caps _ _ d) ↔
    ∀ x : Bits V, Clique.cuts a b x ⬝ᵥ z =
      (x (p i) + x (p (after m i))) + cyclic n (x ∘ y) ⬝ᵥ w := by
  have eq := congrArg dual ((sphereDual _ _ _ _).mp atlas.sphere)
  rw [dual_dual] at eq
  rw [← eq,mem_dual]
  have eval (x : Bits V) :
      Clique.cuts (starts a (Sum.elim p y)) (ends b (Sum.elim p y) (after m) (after n)) x
        ⬝ᵥ Sum.elim z (Sum.elim (Pi.single i 1) w) =
        Clique.cuts a b x ⬝ᵥ z + ((x (p i) + x (p (after m i))) +
          cyclic n (x ∘ y) ⬝ᵥ w) := by
    rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
    change Clique.cuts a b x ⬝ᵥ z +
      (cyclic m (x ∘ p) ⬝ᵥ Pi.single i 1 + cyclic n (x ∘ y) ⬝ᵥ w) = _
    rw [dotProduct_single,mul_one]
    rfl
  have zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h x
    have h' := h _ ⟨x,rfl⟩
    rwa [eval,zero] at h'
  rintro h _ ⟨x,rfl⟩
  rw [eval,zero]
  exact h x

theorem openFace : OpenFace := by
  intro E V F _ _ _ m n a b p y c d q r atlas i j k z w hz hw
  let atPos (i : Fin (n+1)) : Bits (Fin (n+1)) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  let diff := atPos j + atPos k
  have kill (x) (_ : x ∈ (⊤ : Space (Fin (n+1)))) (h : cyclic n x = 0) : diff x = 0 := by
    obtain ⟨v,constant⟩ := (cycleLaws n).1 x h
    change x j + x k = 0
    rw [constant,constant,CharTwo.add_self_eq_zero]
  obtain ⟨u,read⟩ := descendDot ⊤ (cyclic n) diff kill
  have mem := (face_test atlas i (z+w) u).mpr (by
    intro x
    rw [dotProduct_add,hz x,hw x,← read (x ∘ y) trivial]
    change _ = _ + (x (y j) + x (y k))
    ac_rfl)
  obtain ⟨g,eq⟩ := mem
  refine ⟨fun v ↦ g (.inl v) + g (.inr false),?_,?_⟩
  · exact funext fun l ↦ congrFun eq (.inr (.inl l))
  funext e
  change (g (.inl (c e)) + g (.inr false)) + (g (.inl (d e)) + g (.inr false)) = _
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  exact congrFun eq (.inl e)

theorem closeFace : CloseFace := by
  intro E V F _ _ _ m n a b p y c d q r atlas i f outer inner
  have mem : Sum.elim (Clique.cuts c d f) (Sum.elim (Pi.single i 1) (0 : Bits (Fin (n+1)))) ∈
      graph (faces c (Sum.elim q r)) (caps _ _ d) := by
    refine ⟨Sum.elim f 0,?_⟩
    funext e
    rcases e with e | (j | k)
    · rfl
    · exact (add_zero (f (q j))).trans (congrFun outer j)
    exact (add_zero (f (r k))).trans (congrFun inner k)
  intro x
  simpa only [dotProduct_zero,add_zero] using (face_test atlas i _ _).mp mem x

end GroupOptimization.GeneralDeltaIP.Angular

import GeneralDeltaIP.Paper3.KpExtractGroup

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k n : ℕ} {U V R A : Space E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {T : E → Set M} {good : E → (M → Word k) → Prop} {Γ : Space (Fin k)}
  {h : E → M → Word k} {p : M ⊕ E → Word k} {r : E → M}
  {J : E → Set E} {slot : E → M → E}

variable {W : Set (M ⊕ E)} {i : E} {v : M}


def Installed (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (T : E → Set M)
    (r : E → M) (h : E → M → Word k) (J : E → Set E) (slot : E → M → E) :=
  ∀ i, Slots (privateSpace A tag i) (tag ⁻¹' {i}) f g (T i) (r i)
    (fun v ↦ h i (r i) + h i v) (J i) (slot i)

def pins (tag : E → E) (J : E → Set E) (W : Set (M ⊕ E)) :=
  {e | e ∈ J (tag e) ∧ Sum.inr (tag e) ∈ W}

def Used (T : E → Set M) (r : E → M) (W : Set (M ⊕ E)) (i : E) (v : M) :=
  v ∈ T i ∧ v ≠ r i ∧ Sum.inr i ∈ W ∧ Sum.inl (r i) ∈ W ∧ Sum.inl v ∈ W

def domain (tag : E → E) (T : E → Set M) (r : E → M) (J : E → Set E)
    (slot : E → M → E) (W : Set (M ⊕ E)) :=
  pins tag J W ∪ {e | ∃ i v, Used T r W i v ∧ slot i v = e}

theorem link (ins : Installed A tag f g T r h J slot) (use : Used T r W i v) :
    ∃ w, LocalWord A (pins tag J W) tag (slot i v) w ∧
      f w = pair (r i) v ∧ g w = h i (r i) + h i v := by
  obtain ⟨here,_,w,hw,sub,one,fw,gw⟩ := (ins i).link v use.1 use.2.1
  refine ⟨w,⟨hw.1,one,?_⟩,fw,gw⟩
  intro e he
  rcases sub he with eq|mem
  · subst e
    exact ⟨.inl rfl,rfl⟩
  have cell : tag e = i := (ins i).inside mem
  have same : tag (slot i v) = i := here
  exact ⟨.inr (show e ∈ J (tag e) ∧ Sum.inr (tag e) ∈ W by rw [cell]; exact ⟨mem,use.2.2.1⟩),
    cell.trans same.symm⟩

variable [Fintype E] [Fintype M]

theorem same_domain {x y : Bits E} {a b : Bits M}
    (ins : Installed A tag f g T r h J slot)
    (rx : Reads A f x a) (ry : Reads A f y b)
    (same : Set.EqOn x y (pins tag J W)) (agree : ∀ t, Sum.inl t ∈ W → a t = b t) :
    Set.EqOn x y (domain tag T r J slot W) := by
  have both : x + y ∈ center (⊤ : Space E) (pins tag J W) := by
    refine Wing.mem_center_iff.mpr ⟨Submodule.mem_top,?_⟩
    intro e he
    rw [Pi.add_apply,same he,CharTwo.add_self_eq_zero]
  rintro e (he|⟨i,v,use,rfl⟩)
  · exact same he
  obtain ⟨w,loc,fw,_⟩ := link ins use
  have val := loc.dot both
  rw [dotProduct_add,rx _ loc.1,ry _ loc.1,fw,ScalarChoices.pair_dot,ScalarChoices.pair_dot,
    agree _ use.2.2.2.1,agree _ use.2.2.2.2,CharTwo.add_self_eq_zero,Pi.add_apply] at val
  exact (by decide : ∀ a b : ZMod 2, 0 = a + b → a = b) _ _ val

theorem realize {P : Set E} (dr : dual R = A ⊓ LinearMap.ker f)
    (indep : ∀ x ∈ A, support x ⊆ P → x = 0)
    (x : Bits E) (a : Bits M) : ∃ y ∈ R, Reads A f y a ∧ Set.EqOn y x P := by
  obtain ⟨v,hv,same⟩ := arbitrary indep x
  have vr : v ∈ R := by
    rw [← dual_dual R,dr]
    exact dual_antitone inf_le_left hv
  have allowed : a ∈ dual (pinTrace A P f) := by
    apply mem_dual.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
    rw [indep z mem sub,map_zero,zero_dotProduct]
  obtain ⟨w,hw,read⟩ := (readPins A R P f dr).2 _ allowed
  refine ⟨v+w,R.add_mem vr hw.1,?_,?_⟩
  · intro z hz
    rw [dotProduct_add,mem_dual.mp hv _ hz,zero_add,read _ hz]
  intro e he
  rw [Pi.add_apply,(Wing.mem_center_iff.mp hw).2 e he,add_zero,same he]

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

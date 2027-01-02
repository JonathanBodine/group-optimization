import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Append
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableRecovery
import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.QuotientRank

/-! # Shared projections and sections after narrowing a frame -/

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Binary Relations Device

variable {E M C I : Type} {t : E → C} {s : M → C} {Y U : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem embed_read (S : Set E) (u : Bits E) :
    embed S (restrictCoords (ZMod 2) S u) = S.indicator u := by
  funext e
  by_cases he : e ∈ S <;> simp [embed,restrictCoords,Set.indicator,he]

private theorem read_embed (S : Set E) (x : Bits S) :
    restrictCoords (ZMod 2) S (embed S x) = x := by
  funext e
  simp [restrictCoords,embed,e.property]

private theorem extend (fr : Frame t s Y f) (X : Set C)
    {x : Bits (t ⁻¹' X)} (hx : x ∈ project Y (t ⁻¹' X)) :
    embed (t ⁻¹' X) x ∈ Y ∧ f (embed (t ⁻¹' X) x) = embed (s ⁻¹' X) (narrow t s X f x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [narrow_apply fr X hu,embed_read,embed_read,fr.blockMap X u hu]
  exact ⟨fr.blocks X u hu,rfl⟩

private theorem exterior_zero {z : Bits (I ⊕ E)} {w : Bits (I ⊕ M)}
    (eq : plus I f z = w) (off : ∀ i, w (.inl i) = 0) :
    Sum.elim (0 : Bits I) (marks I E z) = z := by
  funext j
  cases j with
  | inl i => exact ((congrFun eq (.inl i)).trans (off i)).symm
  | inr => rfl

theorem preserve :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication Block BlockWidth in
    ∀ {E M C I : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype I]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (U : Space E), Frame t s Y f → Realizes Y f U →
      ∀ (X : Set C) (Z : Relations.Rel I (t ⁻¹' X)), Shares U (t ⁻¹' X) Z →
        Realizes (directSum ⊤ (project Y (t ⁻¹' X))) (plus I (narrow t s X f)) Z ∧
          Shares (U.map f) (s ⁻¹' X) (Z.map (plus I (narrow t s X f))) := by
  intro E M C I _ _ _ _ t s Y f U fr real X Z sh
  have proj {z} (hz : z ∈ Z) : marks I _ z ∈ project U (t ⁻¹' X) := by
    rw [← sh.1]
    exact ⟨z,hz,rfl⟩
  have sub : Z ≤ directSum ⊤ (project Y (t ⁻¹' X)) := by
    intro z hz
    exact ⟨Submodule.mem_top,Submodule.map_mono real.1 (proj hz)⟩
  refine ⟨⟨sub,?_⟩,?_,?_⟩
  · intro z hz
    have eq := LinearMap.mem_ker.mp hz.2
    rw [← exterior_zero eq (fun _ ↦ rfl)]
    apply (sh.2 _).mpr
    obtain ⟨mem,act⟩ := extend fr X (x := marks I _ z) hz.1.2
    have zero : narrow t s X f (marks I _ z) = 0 := funext fun j ↦ congrFun eq (.inr j)
    exact real.2 ⟨mem,LinearMap.mem_ker.mpr (by rw [act,zero,map_zero])⟩
  · apply le_antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨u,hu,eq⟩ := proj hz
      refine ⟨f u,⟨u,hu,rfl⟩,?_⟩
      change _ = narrow t s X f (marks I _ z)
      rw [← eq,narrow_apply fr X (real.1 hu)]
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have mem : restrictCoords (ZMod 2) (t ⁻¹' X) u ∈ Z.map (marks I _) := by
      rw [sh.1]
      exact ⟨u,hu,rfl⟩
    obtain ⟨z,hz,eq⟩ := mem
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    change narrow t s X f (marks I _ z) = _
    rw [eq,narrow_apply fr X (real.1 hu)]
  intro y
  constructor
  · rintro ⟨z,hz,eq⟩
    have mem := (sh.2 (marks I _ z)).mp (by rw [exterior_zero eq (fun _ ↦ rfl)]; exact hz)
    have val : narrow t s X f (marks I _ z) = y := funext fun j ↦ congrFun eq (.inr j)
    exact ⟨_,mem,((extend fr X (x := marks I _ z) (sub hz).2).2.trans (congrArg _ val))⟩
  rintro ⟨u,hu,eq⟩
  let x := restrictCoords (ZMod 2) (t ⁻¹' X) u
  have val : narrow t s X f x = y := by
    dsimp only [x]
    rw [narrow_apply fr X (real.1 hu),eq,read_embed]
  obtain ⟨mem,act⟩ := extend fr X (x := x) ⟨u,real.1 hu,rfl⟩
  rw [val,← eq] at act
  refine ⟨_,(sh.2 x).mpr (real.mem mem ⟨u,hu,act.symm⟩),?_⟩
  funext i
  cases i with
  | inl => rfl
  | inr j => exact congrFun val j

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

/-! # Compressing a union of pieces of a projection in the full space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem compress :
    ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (U : Space E) (V W Z : Space F) (h : ℕ) (X : Set C) (j : ↥(t ⁻¹' X) → F),
      Frame t s Y f → Realizes Y f U → Polarity V W → distance W Z ≤ h →
      Injective j → Agrees U Z Subtype.val j →
        ∃ (I : Type) (_ : Fintype I) (e : I ⊕ ↥(t ⁻¹' X) ≃ F) (R : Relations.Rel I (s ⁻¹' X)),
          (∀ x, e (.inr x) = j x) ∧ R = (copies Z e).map (plus I (narrow t s X f)) ∧
          Step V R h ∧ Shares (U.map f) (s ⁻¹' X) R := by
  intro E M C F _ _ _ _ t s Y f U V W Z h X j fr real pol dist inj agr
  obtain ⟨I,inst,e,back⟩ := PotentialTable.completion j inj
  have sh := (align U _ Z j e back).mpr agr
  obtain ⟨real',sh'⟩ := preserve t s Y f U fr real X _ sh
  refine ⟨I,inst,e,_,back,rfl,?_,sh'⟩
  exact moveStep _ _ _ _ V W Z h e
    (append _ _ _ _ (subframe t s Y f fr X)) pol dist real'

theorem quotient_realizes [Fintype E] (h : QuotientDevice.Shows U t s f) :
    Realizes (QuotientDevice.product U t) f U :=
  ⟨QuotientDevice.le_product U t, h.zero.le.trans (Focus.pieces_le U t)⟩

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

end

/-! # Transporting the protected union through a choice of polarity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem switch :
    ∀ {E F : Type} [Fintype E] [Fintype F] (V W Z : Space F) (U R : Space E)
      (i : E → F) (S : Set E) (h : ℕ),
      Polarity V W → distance W Z ≤ h → Keeps U Z i S → Polarity U R →
      ∃ W' Z' : Space F, Polarity V W' ∧ distance W' Z' ≤ h ∧ Keeps R Z' i S := by
  intro E F _ _ V W Z U R i S h pol dist agree turn
  rcases turn with rfl|rfl
  · exact ⟨W,Z,pol,dist,agree⟩
  refine ⟨dual W,dual Z,?_,by rwa [distance_dual],agree.2,?_⟩
  · rcases pol with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl (dual_dual _)
  simpa only [dual_dual] using agree.1

theorem applyQuotient :
    ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
      (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M)
      (U R : Space E) (V W Z : Space F) (h : ℕ) (X : Set C) (i : E → F),
      QuotientDevice.Clean R t → QuotientDevice.Shows R t s f → Polarity U R →
      Polarity V W → distance W Z ≤ h → Injective i → Keeps U Z i (t ⁻¹' X) →
        ∃ (I : Type) (_ : Fintype I) (T : Relations.Rel I (s ⁻¹' X)),
          Step V T h ∧ Shares (R.map f) (s ⁻¹' X) T := by
  intro E M C F _ _ _ _ t s f U R V W Z h X i clean display turn pol dist inj agree
  obtain ⟨W',Z',pol',dist',agree'⟩ := switch V W Z U R i _ h pol dist agree turn
  obtain ⟨I,inst,_,T,_,_,step,shares⟩ := compress t s _ f R V W' Z' h X (i ∘ Subtype.val)
    (QuotientDevice.frameOn _ _ _ _ clean display) (quotient_realizes display)
    pol' dist' (inj.comp Subtype.val_injective) agree'
  exact ⟨I,inst,T,step,shares⟩

end GroupOptimization.DeltaModularIP.Shared.PartialDevice

end

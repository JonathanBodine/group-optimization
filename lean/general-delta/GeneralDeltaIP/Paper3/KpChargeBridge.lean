import GeneralDeltaIP.Paper3.KpChargeAtom
import GeneralDeltaIP.Paper3.KpChargeTriple

/-!
# A two-contact cell exposes two star arms or a single physical edge
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {x w : Bits E} {a b : M}

theorem bridge_clean (eq : sees X t f R i = {a,b}) (fx : f x = pair a b) (gx : g x = 0) :
    CleanWord X t f g R i x := by
  unfold CleanWord
  rw [eq]
  rintro u (rfl|rfl) v (rfl|rfl) ne
  · exact (ne rfl).elim
  · exact ⟨rfl,fx,gx⟩
  · exact ⟨Set.pair_comm _ _,fx.trans (flip_pair _ _),gx⟩
  exact (ne rfl).elim

theorem bridge_read (ex : Pair.Elementary X x) (ne : a ≠ b) (fx : f x = pair a b)
    {e : E} (he : e ∈ support x) {u : M} (hu : u ∈ ({a,b} : Set M)) :
    ∀ z ∈ center X (support x)ᶜ, z e = f z u := by
  intro z hz
  rcases elementary_values ex hz with rfl|rfl
  · simp
  rw [nz_one he,fx]
  exact (nz_one (show u ∈ support (pair a b) by rwa [support_pair ne])).symm

variable [Fintype M]

theorem bridge_frame (ex : Pair.Elementary X x) (ne : a ≠ b)
    (fx : f x = pair a b) (gx : g x = 0) (sub : ({a,b} : Set M) ⊆ R)
    (many : (support x).Nontrivial) (even : ∀ z ∈ X, ∑ v, f z v = 0) :
    Equipped (center X (support x)ᶜ) (support x) f g R {a,b} := by
  have hx : x ∈ center X (support x)ᶜ := Section.mem.mpr ⟨ex.1,Set.Subset.rfl⟩
  refine ⟨⟨⟨a,by simp,b,by simp,ne⟩,sub,fun _ h ↦ (Section.mem.mp h).2,?_,
    fun z hz ↦ even _ (Section.mem.mp hz).1,?_⟩,?_,?_⟩
  · intro z hz
    rcases elementary_values ex hz with rfl|rfl
    · simp
    rw [fx,support_pair ne]
  · rintro u (rfl|rfl) v (rfl|rfl) uv
    · exact (uv rfl).elim
    · exact ⟨x,hx,fx,gx⟩
    · exact ⟨x,hx,fx.trans (flip_pair _ _),gx⟩
    exact (uv rfl).elim
  · obtain ⟨e,he,d,hd,ed⟩ := many
    let j (u : M) := if u = a then e else d
    have inside (u) (_ : u ∈ ({a,b} : Set M)) : j u ∈ support x := by
      unfold j
      split
      · exact he
      exact hd
    refine ⟨j,inside,?_,fun u hu ↦ bridge_read ex ne fx (inside u hu) hu⟩
    rintro u (rfl|rfl) v (rfl|rfl) eq <;> simp_all [j,Ne.symm]
  intro e he
  exact ⟨a,Set.mem_insert _ _,bridge_read ex ne fx he (Set.mem_insert _ _)⟩

variable [Fintype E]

theorem two (vis : Visible X t f g R Y) (size : (sees X t f R i).ncard = 2)
    (sub : support w ⊆ t ⁻¹' {i}) :
    ∃ c : Choice X t f g R Y i, w ∉ privateSpace X t i → c.resp w (.inr i) = 1 := by
  obtain ⟨a,b,ab,eq⟩ := Set.ncard_eq_two.mp size
  have ha : a ∈ sees X t f R i := by simp [eq]
  have hb : b ∈ sees X t f R i := by simp [eq]
  obtain ⟨x,ex,fx,gx⟩ := allTraversals _ _ _ _ _ _ vis i a ha b hb ab
  have inside := (Section.mem.mp ex.1).2
  by_cases many : (support x).Nontrivial
  · have into : ({a,b} : Set M) ⊆ R := by rw [← eq]; exact Set.inter_subset_right
    apply armed vis inside _ sub
    rw [eq]
    exact bridge_frame ex ab fx gx into many (fun _ h ↦ vis.even _ (Section.mem.mp h).1)
  obtain ⟨e,he⟩ := Function.ne_iff.mp ex.2.1
  obtain ⟨p,busy⟩ := pivot (Spokes.component vis ha) sub inside ⟨e,he⟩
  refine ⟨atomChoice vis ex p (bridge_clean eq fx gx) he,?_⟩
  intro act
  obtain ⟨u,hu,v,hv,diff⟩ := residual_slots ex.1 ex.2.1 (p.supported w) (busy act)
  exact (diff (congrArg (p.residue w) (Set.not_nontrivial_iff.mp many hu hv))).elim

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3

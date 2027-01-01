import GeneralDeltaIP.Paper3.KpExtractWires

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k n : ℕ} {U V R A : Space E} {tag : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {T : E → Set M} {good : E → (M → Word k) → Prop} {Γ : Space (Fin k)}
  {h : E → M → Word k} {p : M ⊕ E → Word k} {r : E → M}
  {J : E → Set E} {slot : E → M → E}


variable {D : Fin n → Set (M ⊕ E)} {W : Set (M ⊕ E)}

theorem contract (data : Branches T Γ h p D) (attached : Attached T h p D r)
    (sub : ∀ i, D i ⊆ W)
    (graph : GraphList U (src (T := T) (r := r) (W := W)) dst (label h p)) :
    ∃ P : Set E, GraphList (center U P) (fun z : Edge n × ↥Γ ↦ z.1.val.1)
      (fun z ↦ z.1.val.2) (fun z ↦ z.2.val) := by
  obtain ⟨ord,read,lift⟩ := graph
  choose q val ends using fun z : Edge n × ↥Γ ↦ crossing data attached sub z.1.property.ne z.2
  let F : Set (LinkAt T r W) := internal D h p
  have cross (u : Bits M) (a : Bits (Fin n))
      (eq : ∀ i v, Sum.inl v ∈ D i → u v = a i) (z : Edge n × ↥Γ) :
      u (src (q z)) + u (dst (q z)) = a z.1.val.1 + a z.1.val.2 := by
    rcases ends z with ⟨ha,hb⟩|⟨hb,ha⟩
    · rw [eq _ _ ha,eq _ _ hb]
    rw [eq _ _ hb,eq _ _ ha,add_comm]
  refine ⟨ord '' F,ord ∘ q,?_,?_⟩
  · intro x hx
    obtain ⟨y,u,get⟩ := read _ hx.1
    have agree (e) (he : e ∈ F) : y (src e) = y (dst e) := by
      have bit := (Wing.mem_center_iff.mp hx).2 _ (Set.mem_image_of_mem ord he)
      rw [get,he.2,zero_dotProduct,add_zero] at bit
      exact add_right_cancel (bit.trans (CharTwo.add_self_eq_zero _).symm)
    choose v hv using data.active
    let a := fun i ↦ y (base r (v i))
    have eq (i t) (ht : Sum.inl t ∈ D i) : y t = a i := by
      obtain ⟨_,_,part,path⟩ := data.conn _ _ ht _ (hv i)
      exact constant attached sub agree path part
    refine ⟨a,u,?_⟩
    intro z
    rw [Function.comp_apply,get,cross y a eq,val]
  intro a u
  obtain ⟨y,same,_⟩ := glue (S := fun i ↦ Sum.inl ⁻¹' D i)
    (fun _ _ ne ↦ (data.apart ne).preimage Sum.inl) (fun i _ ↦ a i) 0
  have eq (i t) (ht : Sum.inl t ∈ D i) : y t = a i := same i ht
  obtain ⟨x,hx,get⟩ := lift y u
  refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    obtain ⟨i,ha,hb⟩ := he.1
    rw [get,eq i _ ha,eq i _ hb,he.2,zero_dotProduct,add_zero,CharTwo.add_self_eq_zero]
  intro z
  rw [Function.comp_apply,get,cross y a eq,val]

theorem combine_center (U : Space E) (P Q : Set E) :
    center U (P ∪ Q) = center (center U P) Q := by
  ext x
  simp only [Wing.mem_center_iff]
  constructor
  · rintro ⟨hx,zero⟩
    exact ⟨⟨hx,fun _ h ↦ zero _ (.inl h)⟩,fun _ h ↦ zero _ (.inr h)⟩
  rintro ⟨⟨hx,zp⟩,zq⟩
  exact ⟨hx,fun _ h ↦ h.elim (zp _) (zq _)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

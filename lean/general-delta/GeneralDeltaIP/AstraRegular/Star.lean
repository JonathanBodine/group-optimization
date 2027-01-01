import GeneralDeltaIP.AstraRegular.Product

/-! # An elementary private reading leaves one free bit -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

open Binary Relations Device Function Block
open scoped Classical

variable {E I : Type} {R : Relations.Rel E I}

variable {D : Normal R} {a b : Form I}

def StarAt (_D : Normal R) (a b : Form I) (Q : Set E) (i j p : E) :=
  ∀ z u v w, (∃ x ∈ outputAt R z Q, x i = u ∧ x j = v ∧ x p = w) ↔
    u = a z + w ∧ v = b z + w

private theorem one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

theorem minor [Fintype E] (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) (mix : Mixed D a b) :
    ∃ (Q : Set E) (i j p : E), (∀ e ∈ Q, part D e = 0) ∧ i ≠ j ∧ i ≠ p ∧ j ≠ p ∧
      p ∈ D.P ∧ i ∉ Q ∧ j ∉ Q ∧ p ∉ Q ∧ StarAt D a b Q i j p := by
  obtain ⟨i,j,hi,hj,x,hx,xi,xj⟩ := mix
  let Q := zeroPart D \ support x
  have ni : i ∉ zeroPart D := fun h ↦ na (hi.symm.trans h)
  have nj : j ∉ zeroPart D := fun h ↦ nb (hj.symm.trans h)
  have choose : ∃ p ∈ D.P, x p ≠ 0 := by
    by_contra! miss
    have zero : restrictCoords (ZMod 2) D.P x = 0 := funext fun i ↦ miss i i.property
    exact xi (congrFun (show extend D x = 0 by rw [extend,LinearMap.comp_apply,zero,map_zero]) i)
  obtain ⟨p,hp,xp⟩ := choose
  have pp : p ∈ zeroPart D := private_sub D hp
  have atp : extend D x p = 1 := (D.slots _ ⟨p,hp⟩).trans (one _ xp)
  have ai (z) : D.α z i = a z := DFunLike.congr_fun hi _
  have bj (z) : D.α z j = b z := DFunLike.congr_fun hj _
  refine ⟨Q,i,j,p,fun _ h ↦ h.1,fun e ↦ ne (hi.symm.trans ((congrArg (part D) e).trans hj)),
    fun e ↦ ni (e.symm ▸ pp),fun e ↦ nj (e.symm ▸ pp),hp,fun h ↦ ni h.1,fun h ↦ nj h.1,
    fun h ↦ h.2 xp,?_⟩
  intro z u v w
  constructor
  · rintro ⟨y,hy,rfl,rfl,rfl⟩
    obtain ⟨⟨t,rfl⟩,pin⟩ := (out D _ _ _).mp hy
    let r := (zeroPart D).indicator (D.β t)
    have sub : support r ⊆ support x := by
      intro k hk
      have zero : k ∈ zeroPart D := Set.support_indicator_subset hk
      rw [mem_support,show r = (zeroPart D).indicator (D.β t) from rfl,Set.indicator_of_mem zero] at hk
      by_contra miss
      have h := pin k ⟨zero,miss⟩
      exact hk (by simpa [(zeroPart_iff D).mp zero z] using h)
    have eq : D.β t = extend D r := by
      unfold extend r
      rw [LinearMap.comp_apply,recover]
    rcases Clique.WordPlane.tiny hx (codeword D t) sub with h|h
    · rw [eq,show r = 0 from h,map_zero,add_zero,ai,bj,D.zero _ _ hp,add_zero,add_zero]
      exact ⟨rfl,rfl⟩
    rw [eq,show r = x from h]
    simp [ai,bj,D.zero _ _ hp,atp,one _ xi,one _ xj]
  rintro ⟨rfl,rfl⟩
  let t := w • restrictCoords (ZMod 2) D.P x
  have eq : D.β t = w • extend D x := map_smul _ _ _
  refine ⟨_,⟨word D z t,?_⟩,?_,?_,?_⟩
  · intro e he
    have zero : extend D x e = 0 := ((Set.indicator_of_mem he.1 _).symm.trans
      (congrFun (project_extend D hx.1) e)).trans (not_ne_iff.mp he.2)
    simp [eq,(zeroPart_iff D).mp he.1 z,zero]
  · simp [eq,ai,one _ xi]
  · simp [eq,bj,one _ xj]
  simp [eq,D.zero _ _ hp,atp]

theorem sum_mark [Fintype E] (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) (mix : Mixed D a b) :
    a+b ∈ marked R := by
  obtain ⟨Q,i,j,p,_,_,_,_,_,_,_,_,read⟩ := minor na nb ne mix
  have diff : a+b ≠ 0 := by
    intro eq
    exact ne (LinearMap.ext fun z ↦ (by decide : ∀ u v : ZMod 2, u+v = 0 → u=v)
      _ _ (DFunLike.congr_fun eq z))
  refine ⟨diff,insert i (insert j Q),Set.subset_univ _,?_⟩
  ext z
  rw [attain,LinearMap.mem_ker,LinearMap.add_apply]
  constructor
  · rintro ⟨x,hx,pin⟩
    obtain ⟨u,v⟩ := (read z 0 0 (x p)).mp ⟨x,⟨hx,fun e he ↦ pin _ (.inr (.inr he))⟩,
      pin i (.inl rfl),pin j (.inr (.inl rfl)),rfl⟩
    exact (by decide : ∀ a b t : ZMod 2, 0 = a+t → 0 = b+t → a+b=0) _ _ _ u v
  intro eq
  obtain ⟨x,⟨hx,pin⟩,iz,jz,_⟩ := (read z 0 0 (a z)).mpr
    ((by decide : ∀ a b : ZMod 2, a+b=0 → 0 = a+a ∧ 0 = b+a) _ _ eq)
  refine ⟨x,hx,?_⟩
  rintro k (rfl|rfl|hk)
  · exact iz
  · exact jz
  exact pin _ hk

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

import TrimodularIP.Linkage.Neighbor
import TrimodularIP.Caps.Det

/-! # Four simultaneous columns for neighboring directions and two lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


omit [Fintype ι] in
theorem Turn.pivot (hd : Turn D I x d) (he : position D i d = 1) : Pivot D d i := by
  refine ⟨he,fun y hz hy ↦ ?_⟩
  obtain ⟨t,rfl⟩ := hd.line y (mem_kernel.mpr fun i hi ↦ hz i (mem_kernel.mp hd.kernel i hi))
    (fun i _ hi ↦ hz _ hi)
  simp [he] at hy
  simp [hy]

theorem Turn.bound (hd : Turn D I x d) (hm : MassRows D F γ) : Bounded D F d := by
  obtain ⟨i,_,hi⟩ := hd.active
  exact (hd.pivot hi).bound hm

theorem Turn.bit (hd : Turn D I x d) (h : LocalData D F γ I) (he : 0 < position D i d) :
    position D i d = 1 := by
  obtain ⟨j,_,hj⟩ := hd.active
  obtain ⟨q,hq⟩ := (Reading.pos i).integral h hd.kernel (hd.pivot hj)
  have h₁ : 0 < q := by exact_mod_cast (show 0 < (q:ℝ) by linarith)
  have h₂ : q ≤ 1 := by
    exact_mod_cast (show (q:ℝ) ≤ 1 by linarith [(abs_le.mp ((hd.bound h.rows).pos i)).2])
  rw [hq,show q = 1 by omega,Int.cast_one]

theorem on_site (h : LocalData D F γ I) (hx : x ∈ Lifts D I i) (hj : j ∈ I) :
    position D j x = if j = i then 1 else 0 := by
  obtain ⟨r,hr,rfl⟩ := hx
  simp [position_apply,(lift_mem h hr).2 j hj,bit]

theorem Neighbor.joint (hn : Neighbor D I z d e) (h : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j) (hx' : Below D x z) (hy' : Below D y z) :
    Joint D ![x,y,d,e] := by
  obtain ⟨a,ha,ha',ha''⟩ := hn.left
  obtain ⟨b,hb,hb',hb''⟩ := hn.right
  have had := hn.first.bit h ha'
  have hd (i) (hi : i ∈ I) : position D i d = 0 := mem_kernel.mp hn.first.kernel i hi
  have he (i) (hi : i ∈ I) : position D i e = 0 := mem_kernel.mp hn.second.kernel i hi
  refine ⟨![i,j,a,b],?_,?_⟩
  · intro s t
    fin_cases s <;> fin_cases t <;>
      simp [on_site h hx hi,on_site h hx hj,on_site h hy hi,on_site h hy hj,hne,hne.symm,
        hx' _ ha,hy' _ ha,hx' _ hb,hy' _ hb,had,ha'',hb',hb'',hd _ hi,hd _ hj,he _ hi,he _ hj]
  intro w hz hp
  have hk : w ∈ kernel D I := by
    apply mem_kernel.mpr
    intro l hl
    by_cases hli : l = i
    · subst l;exact hp 0
    by_cases hlj : l = j
    · subst l;exact hp 1
    apply hz l
    intro s
    fin_cases s <;> simp [on_site h hx hl,on_site h hy hl,hli,hlj,hd _ hl,he _ hl]
  obtain ⟨s,t,rfl⟩ := hn.plane w hk (by
    intro l hl hld hle
    apply hz l
    intro s
    fin_cases s <;> simp [hx' _ hl,hy' _ hl,hld,hle])
  have hs : position D a (s • d + t • e) = 0 := hp 2
  have ht : position D b (s • d + t • e) = 0 := hp 3
  simp [had,ha'',hb',hb''] at hs ht
  simp [hs,ht]

end GroupOptimization.TrimodularIP.Linkage

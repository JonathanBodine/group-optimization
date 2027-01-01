import GeneralDeltaIP.AstraPlanar.SignedPath

/-! # Separation by the corner values of a signed walk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

variable {S T : Set Node} {H : Height}

def label (p : ℕ) (H : Height) : Node → ℤ
  | .inl k => atRim p H (k+1)
  | .inr (_,r,a) => H r a

private theorem off_edge (h : Integrates x H) (g : ∀ e, x e ≠ 0 → tail e ∈ S ∧ head e ∈ S)
    (e : Arc p m) (ht : tail e ∉ S) (hh : head e ∉ S) :
    label p H (tail e) = label p H (head e) := by
  rcases e with ⟨r,a,k⟩
  fin_cases k <;> simp [tail,head,west,south] at ht hh ⊢
  · split_ifs at ht ⊢ with z
    · simp [label,atRim,z,show p-(p-1-r.val+1) = r.val by omega,
        show p-1-r.val+1-p = 0 by omega]
    · let b : Fin m := ⟨a.val-1,by omega⟩
      have h0 : x (r,b,1) = 0 := by
        by_contra ne
        exact ht (by simpa [tail,b] using (g _ ne).1)
      have eq := (h.2 r b).2.1
      rw [line_at,h0,eq_comm,sub_eq_zero] at eq
      simpa [label,b,show a.val-1+1 = a.val by omega] using eq
  · split_ifs at hh ⊢ with z
    · have h0 : x (r,a,1) = 0 := by
        by_contra ne
        exact ht (by simpa [tail] using (g _ ne).1)
      have eq := (h.2 r a).2.1
      rw [line_at,h0,eq_comm,sub_eq_zero] at eq
      simpa [label,atRim,z,show p-(p+a.val+1) = 0 by omega,
        show p+a.val+1-p = a.val+1 by omega] using eq
    · let s : Fin p := ⟨r.val-1,by omega⟩
      have h0 : x (s,a,0) = 0 := by
        by_contra ne
        exact hh (by simpa [head,s] using (g _ ne).2)
      have eq := (h.2 s a).1
      rw [line_at,h0,eq_comm,sub_eq_zero] at eq
      simpa [label,s,show r.val-1+1 = r.val by omega] using eq.symm
  · rfl

private theorem along_second {u v} (h : Integrates x H)
    (g : ∀ e, x e ≠ 0 → tail e ∈ S ∧ head e ∈ S) (d : Disjoint S T)
    (w : Relation.ReflTransGen (fun u v ↦ u ∈ T ∧ v ∈ T ∧ Edge p m u v) u v) :
    label p H u = label p H v := by
  induction w with
  | refl => rfl
  | tail _ h' ih =>
    obtain ⟨hu,hv,e,h'⟩ := h'
    apply ih.trans
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact off_edge h g e (Set.disjoint_left.mp d.symm hu) (Set.disjoint_left.mp d.symm hv)
    · exact (off_edge h g e (Set.disjoint_left.mp d.symm hv) (Set.disjoint_left.mp d.symm hu)).symm

theorem nonalternation : Nonalternation := by
  intro p m i j k l ij _ kl _ S T d h h'
  obtain ⟨x,g,b⟩ := signedPath h
  obtain ⟨H,y⟩ := integrate (x := x) (fun a r c ↦ by rw [b]; simp [unit])
  have eq := along_second y g d h'
  rw [label,label,atRim_walk y b,atRim_walk y b] at eq
  split_ifs at eq <;> omega

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar

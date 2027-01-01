import GeneralDeltaIP.AstraDisk.Rotation

/-! # Each sector of a vertex is read once from either end -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

lemma Drawing.turning [Finite E] (g : Drawing a b J W) (hx : x ∈ W)
    (s : TwoFaces J W L R) :
    ∃ σ : Equiv.Perm (AtVertex J x), ∃ f : AtVertex J x → Set Plane,
      ∀ e, ({L e.val,R e.val} : Set (Set Plane)) = {f e,f (σ e)} := by
  obtain ⟨r,hr⟩ := g.poly.localRadius x
  obtain ⟨φ,v⟩ := g.rotation hx
  have fin := g.poly.dirs x
  by_cases sub : (directions (drawn J W) x).Subsingleton
  · refine ⟨Equiv.refl _,fun e ↦ L e.val,?_⟩
    intro e
    obtain ⟨t,ht,lt,m⟩ := g.short hx (v e) hr.1
    have unique := onSlit fin hr ht lt (φ e).property sub
    rw [s _ _ m] at unique
    have eq : L e.val = R e.val := unique (by simp) (by simp)
    simp [eq]
  obtain ⟨σ,rot⟩ := consecutive.perm fin (Set.not_subsingleton_iff.mp sub)
  let f := fun d : ↥(directions (drawn J W) x) ↦ facing (drawn J W) (wedge x d (σ d) r)
  let ρ : Equiv.Perm (AtVertex J x) := (φ.trans σ.symm).trans φ.symm
  refine ⟨ρ,f ∘ φ,?_⟩
  intro e
  obtain ⟨t,ht,lt,m⟩ := g.short hx (v e) hr.1
  have prev := rot (σ.symm (φ e))
  rw [σ.apply_symm_apply] at prev
  rw [← s _ _ m,onRadius fin hr ht lt (φ e).property prev (rot (φ e))]
  simp only [ρ,f,comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact pair_comm _ _

lemma pairCases {α : Type*} {u v p q : α} (h : ({u,v} : Set α) = {p,q}) :
    (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  have a : u ∈ ({p,q} : Set α) := h.le (by simp)
  have b : v ∈ ({p,q} : Set α) := h.le (by simp)
  have c : p ∈ ({u,v} : Set α) := h.ge (by simp)
  have d : q ∈ ({u,v} : Set α) := h.ge (by simp)
  simp only [mem_insert_iff,mem_singleton_iff] at a b c d
  grind

lemma pairAdd {α M : Type*} [AddCommMonoid M] (f : α → M) {u v p q : α}
    (h : ({u,v} : Set α) = {p,q}) : f u + f v = f p + f q := by
  rcases pairCases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

lemma doubleZero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 from by decide,zero_mul]

lemma Drawing.sectorsEven [Fintype E] (g : Drawing a b J W) (hx : x ∈ W)
    (s : TwoFaces J W L R) (z : Set Plane → ZMod 2) :
    ∑ e : AtVertex J x, (z (L e.val) + z (R e.val)) = 0 := by
  obtain ⟨σ,f,pair⟩ := g.turning hx s
  calc
    _ = ∑ e : AtVertex J x, (z (f e) + z (f (σ e))) :=
      Finset.sum_congr rfl fun e _ ↦ pairAdd z (pair e)
    _ = 0 := by
      rw [Finset.sum_add_distrib,Equiv.sum_comp σ (fun e ↦ z (f e)),doubleZero]

end GroupOptimization.GeneralDeltaIP.Astra.Disk

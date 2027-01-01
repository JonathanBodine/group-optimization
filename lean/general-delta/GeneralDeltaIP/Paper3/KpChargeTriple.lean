import GeneralDeltaIP.Paper3.KpChargeSteer

/-!
# The three-contact private plane and its label readings
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} {k : ℕ} {X : Space E} {D : Set E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R T Y : Set M} {i : E} {j : M → E} {x y : Bits E} {a b c : M}

theorem flip_pair (a b : M) : pair a b = pair b a := add_comm _ _

theorem join_pair (a b c : M) : pair a b + pair a c = pair b c := by
  ext d
  simp only [pair,Pi.add_apply]
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

theorem triple_links (hx : x ∈ X) (hy : y ∈ X) (fx : f x = pair a b) (fy : f y = pair a c)
    (gx : g x = 0) (gy : g y = 0) :
    ∀ u ∈ ({a,b,c} : Set M), ∀ v ∈ ({a,b,c} : Set M), u ≠ v →
      ∃ z ∈ X, f z = pair u v ∧ g z = 0 := by
  have fxy : f (x + y) = pair b c := by rw [map_add,fx,fy,join_pair]
  have gxy : g (x + y) = 0 := by rw [map_add,gx,gy,add_zero]
  rintro u (rfl|rfl|rfl) v (rfl|rfl|rfl) ne
  · exact (ne rfl).elim
  · exact ⟨x,hx,fx,gx⟩
  · exact ⟨y,hy,fy,gy⟩
  · exact ⟨x,hx,fx.trans (flip_pair _ _),gx⟩
  · exact (ne rfl).elim
  · exact ⟨x + y,X.add_mem hx hy,fxy,gxy⟩
  · exact ⟨y,hy,fy.trans (flip_pair _ _),gy⟩
  · exact ⟨x + y,X.add_mem hx hy,fxy.trans (flip_pair _ _),gxy⟩
  exact (ne rfl).elim

theorem triple_distinct (hx : x ∈ X) (hy : y ∈ X) (fx : f x = pair a b) (fy : f y = pair a c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (u : M) (hu : u ∈ ({a,b,c} : Set M))
    (v : M) (hv : v ∈ ({a,b,c} : Set M)) (eq : ∀ z ∈ X, f z u = f z v) : u = v := by
  have p := eq x hx
  have q := eq y hy
  rw [fx] at p
  rw [fy] at q
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    simp_all [pair,Ne.symm]

variable [Fintype E]

/-- The two independent pairs read the whole plane. -/
theorem read_plane (rank : finrank (ZMod 2) X = 2)
    (hx : x ∈ X) (hy : y ∈ X) (fx : f x = pair a b) (fy : f y = pair a c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ z ∈ X, z = f z b • x + f z c • y := by
  let L : X →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    (((LinearMap.proj b).comp f).comp X.subtype).prod (((LinearMap.proj c).comp f).comp X.subtype)
  let encode (u v : ZMod 2) : X := ⟨u • x + v • y,X.add_mem (X.smul_mem _ hx) (X.smul_mem _ hy)⟩
  have eq (u v) : L (encode u v) = (u,v) := by
    change (f (u • x + v • y) b, f (u • x + v • y) c) = (u,v)
    simp [fx,fy,pair,ab.symm,ac.symm,bc,bc.symm]
  have inj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [rank,Module.finrank_prod,Module.finrank_self])).mpr
      (fun p ↦ ⟨encode p.1 p.2,eq _ _⟩)
  intro z hz
  exact congrArg Subtype.val (inj (show L ⟨z,hz⟩ = L (encode (f z b) (f z c)) from (eq _ _).symm))

theorem triple_cover (rank : finrank (ZMod 2) X = 2)
    (hx : x ∈ X) (hy : y ∈ X) (fx : f x = pair a b) (fy : f y = pair a c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cover : D ⊆ support x ∪ support y) (e : E) (he : e ∈ D) :
    ∃ v ∈ ({a,b,c} : Set M), ∀ z ∈ X, z e = f z v := by
  have copy (v) (inT : v ∈ ({a,b,c} : Set M)) (xe : x e = f x v) (ye : y e = f y v) :
      ∃ v ∈ ({a,b,c} : Set M), ∀ z ∈ X, z e = f z v := by
    refine ⟨v,inT,?_⟩
    intro z hz
    rw [read_plane rank hx hy fx fy ab ac bc z hz]
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,xe,ye]
  by_cases nz : x e ≠ 0
  · by_cases ny : y e ≠ 0
    · exact copy a (by simp) (by simp [fx,pair,nz_one nz,ab]) (by simp [fy,pair,nz_one ny,ac])
    exact copy b (by simp) (by simp [fx,pair,nz_one nz,ab.symm])
      (by simp [fy,pair,not_ne_iff.mp ny,ab.symm,bc])
  have ny : y e ≠ 0 := (cover he).resolve_left nz
  exact copy c (by simp) (by simp [fx,pair,not_ne_iff.mp nz,ac.symm,bc.symm])
    (by simp [fy,pair,nz_one ny,ac.symm])

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3

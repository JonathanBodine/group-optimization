import GeneralDeltaIP.Paper3.DiamondModel

/-!
# The checkerboard is an ordinary square-grid subgraph
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}
variable {w' : Bits (Tile n)} {u' : Bits (Place n)} {h v : ℕ → ℕ}

open WallGraph Grid Interior
variable {E P : Type} {a b : E → P} {S : Set E} {i j k l : Fin (m+1)}

def site (n x y : ℕ) : Vertex (2*n) := place n ((x+y)/2) ((2*n+x-y)/2)

theorem site_separate {x y p q : ℕ} (hx : x ≤ 2*n) (hy : y ≤ 2*n)
    (h : (x+y)%2 = 0) (hp : p ≤ 2*n) (hq : q ≤ 2*n) (h' : (p+q)%2 = 0)
    (eq : site n x y = site n p q) : x = p ∧ y = q := by
  have a := congrArg (fun v ↦ v.1.val) eq
  have b := congrArg (fun v ↦ v.2.val) eq
  simp [site,place] at a b
  omega

def near (p q : Vertex n) : Prop :=
  ((p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val) ∧ p.2.val = q.2.val) ∨
  ((p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val) ∧ p.1.val = q.1.val)

theorem grid_edge {p q : Vertex n} (h : near p q) :
    ∃ e : Edge n, Interior.join left right e p q := by
  rcases h with ⟨h|h,same⟩|⟨h|h,same⟩
  · exact ⟨.inl (⟨p.1.val,by omega⟩,p.2),Or.inl ⟨rfl,Prod.ext (Fin.ext h) (Fin.ext same)⟩⟩
  · exact ⟨.inl (⟨q.1.val,by omega⟩,q.2),Or.inr ⟨rfl,Prod.ext (Fin.ext h) (Fin.ext same.symm)⟩⟩
  · exact ⟨.inr (p.1,⟨p.2.val,by omega⟩),Or.inl ⟨rfl,Prod.ext (Fin.ext same) (Fin.ext h)⟩⟩
  exact ⟨.inr (q.1,⟨q.2.val,by omega⟩),Or.inr ⟨rfl,Prod.ext (Fin.ext same.symm) (Fin.ext h)⟩⟩

def point (p : Place n) : Vertex (2*n) := site n p.1.val p.2.val

theorem link (e : Tile n) :
    ∃ j : Edge (2*n), Interior.join left right j (point (corner e)) (point (middle e)) := by
  apply grid_edge
  rcases e with ⟨⟨x,_|_⟩,⟨y,_|_⟩⟩ <;>
    simp [near,point,site,place,corner,middle,edgeCoord,midCoord] <;> omega

def labels (e : Tile n) : Edge (2*n) := Classical.choose (link e)

theorem link_spec (e : Tile n) :
    Interior.join left right (labels e) (point (corner e)) (point (middle e)) :=
  Classical.choose_spec (link e)

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3

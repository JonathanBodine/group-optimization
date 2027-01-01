import GeneralDeltaIP.AstraDisk.Simultaneous
import GeneralDeltaIP.GridBasis.Edges

/-! # The grid model and its independent site switches -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}
    {I : Type} {S : I → Site r} {L R : I → Grid.Vertex n}
    {F : I → Bool → Site r → Prop} {d e : I}

open Grid

lemma simple : Distinct (Interior.left : Edge n → Vertex n) Interior.right := by
  refine ⟨GridBasis.different,?_⟩
  intro e f eq
  apply GridBasis.distinguish
  intro p
  have val (i : Edge n) : difference n p i = p (Interior.left i) + p (Interior.right i) :=
    GridBasis.value p i
  rw [val,val]
  rcases eq with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  rw [l,r,add_comm]

lemma step (e : Edge n) : near (Interior.left e) (Interior.right e) := by
  cases e
  · exact .inl ⟨rfl,rfl⟩
  exact .inr (.inl ⟨rfl,rfl⟩)

lemma label.adjacent (n : ℕ) (e : Link r) :
    label n (lo r e) = label n (hi r e) ∨ near (label n (lo r e)) (label n (hi r e)) := by
  have w := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
  rcases w with ⟨x,y⟩|⟨x,y,_⟩
  · have h : (label n (lo r e)).2 = (label n (hi r e)).2 := by simp [label,y]
    have u : (label n (lo r e)).1.val = (label n (hi r e)).1.val ∨
        (label n (lo r e)).1.val + 1 = (label n (hi r e)).1.val := by
      simp only [label]
      omega
    exact u.imp (fun v ↦ Prod.ext (Fin.ext v) h) (fun v ↦ .inl ⟨v,h⟩)
  have h : (label n (lo r e)).1 = (label n (hi r e)).1 := by simp [label,x]
  have u : (label n (lo r e)).2.val = (label n (hi r e)).2.val ∨
      (label n (lo r e)).2.val + 1 = (label n (hi r e)).2.val := by
    simp only [label]
    omega
  exact u.imp (fun v ↦ Prod.ext h (Fin.ext v)) (fun v ↦ .inr (.inl ⟨h,v⟩))

lemma pick.different {p q : Prop} (ne : i ≠ j) (diff : ¬(p ↔ q)) :
    pick i j p ≠ pick i j q := by
  unfold pick
  split_ifs <;> tauto

def optionAt (S : I → Site r) (L R : I → Grid.Vertex n) (F : I → Bool → Site r → Prop)
    (d : I) (a : Bool) := pick (L d) (R d) (F d a (S d))

namespace Batch
variable (g : Batch r n c S L R F)
include g

lemma model (a : I → Bool) :
    Switch.Model (lo r) (hi r) Interior.left Interior.right (select S L R F a) := by
  refine ⟨fun i ↦ ?_,fun i ↦ (g.live a i).2,simple,fun e ↦ g.contacts a (step e)⟩
  obtain ⟨P,m⟩ := (g.live a i).1
  exact ⟨P,m⟩

lemma reads (a : I → Bool) (d : I) :
    select S L R F a (S d) = optionAt S L R F d (a d) := g.value (g.label_mem d)

lemma different (d : I) : optionAt S L R F d true ≠ optionAt S L R F d false :=
  pick.different (g.cuts d).adj.ne (g.cuts d).flip

lemma constantAt {a b : I → Bool} (h : ∀ d, P = S d → a d = b d) :
    select S L R F a P = select S L R F b P := by
  by_cases w : ∃ d, label n P ∈ blocks L R d
  · obtain ⟨d,m⟩ := w
    rw [g.value m,g.value m]
    by_cases eq : P = S d
    · rw [h d eq]
    have same := (g.cuts d).preserve P eq
    cases a d <;> cases b d <;> simp only [same]
  simp [select,w]

lemma neighbor (a : I → Bool) (u : Link r) (h : S d = lo r u) :
    closeTo (S d) (select S L R F a (hi r u)) := by
  have adj := label.adjacent n u
  rw [← h] at adj
  by_cases w : ∃ e, label n (hi r u) ∈ blocks L R e
  · obtain ⟨e,m⟩ := w
    obtain rfl := g.identify (g.label_mem d) m adj
    exact g.small (g.region.mpr m)
  rw [select,dite_eq_right w]
  rcases adj with eq|k
  · unfold closeTo within close
    rw [eq]
    omega
  have z := k.close
  unfold within close at z
  unfold closeTo within close
  omega

end Batch

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk

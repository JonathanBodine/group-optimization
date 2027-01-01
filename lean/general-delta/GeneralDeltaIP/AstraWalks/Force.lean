import GeneralDeltaIP.AstraWalks.Reorder
import GeneralDeltaIP.FlowEquality.Border

/-! # Forcing the sole partner of every appended basis vector -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}

section
variable {J U K : Type} [Field K] {a : J → U} {M : List J} {R : List U}

def pins (a : J → U) (M : List J) : List (J ⊕ U) :=
  M.flatMap (fun i ↦ [.inl i,.inr (a i)])

@[simp] theorem pin_left {j : J} : Sum.inl j ∈ pins a M ↔ j ∈ M := by simp [pins]

@[simp] theorem pin_right {x : U} : Sum.inr x ∈ pins a M ↔ ∃ i ∈ M, a i = x := by simp [pins,eq_comm]

theorem tidy (inj : Function.Injective a) (n : M.Nodup) (r : R.Nodup)
    (out : ∀ i ∈ M, a i ∉ R) : (pins a M ++ R.map Sum.inr).Nodup := by
  induction M with
  | nil => simpa [pins] using r.map (Sum.inr_injective (α := J))
  | cons i M ih =>
    obtain ⟨d,b⟩ := List.nodup_cons.mp n
    have k := ih b (fun j m ↦ out j (List.mem_cons_of_mem _ m))
    change (Sum.inl i :: Sum.inr (a i) :: (pins a M ++ R.map Sum.inr)).Nodup
    simp [k,d,inj.eq_iff,out i (by simp)]

theorem interleave {L : List U} (inj : Function.Injective a) (n : M.Nodup)
    (l : L.Nodup) (all : ∀ x, x ∈ L) (r : R.Nodup)
    (eq : ∀ x, x ∈ R ↔ ¬ ∃ i ∈ M, a i = x) :
    (M.map Sum.inl ++ L.map Sum.inr).Perm (pins a M ++ R.map Sum.inr) := by
  have h : (M.map Sum.inl ++ L.map Sum.inr : List (J ⊕ U)).Nodup := by
    refine List.nodup_append.mpr ⟨n.map Sum.inl_injective,l.map Sum.inr_injective,?_⟩
    simp
  have d := tidy inj n r (fun i m v ↦ (eq _).mp v ⟨i,m,rfl⟩)
  apply (List.perm_ext_iff_of_nodup h d).mpr
  rintro (i|x)
  · simp
  simp [all x,eq]
  grind

theorem forced [DecidableEq U] (T : Matrix U U K) (inj : Function.Injective a) (n : M.Nodup)
    (out : ∀ i ∈ M, a i ∉ R) :
    pf (border T (fun i ↦ Pi.single (a i) 1)) (pins a M ++ R.map Sum.inr) =
      (-1:K)^M.length * pf (fun x y ↦ T x y) R := by
  induction M with
  | nil =>
    simp only [pins,List.flatMap_nil,List.nil_append,List.length_nil,pow_zero,one_mul,pf_map]
    rfl
  | cons i M ih =>
    obtain ⟨d,b⟩ := List.nodup_cons.mp n
    let B := border T (fun i ↦ Pi.single (a i) 1)
    change pf B (.inl i :: .inr (a i) :: (pins a M ++ R.map Sum.inr)) = _
    rw [pf_cons,contract,contract_zero]
    · unfold B
      rw [ih b (fun j m ↦ out _ (List.mem_cons_of_mem _ m))]
      simp [border,pow_succ]
    rintro (j|x) h
    · rfl
    have ne : x ≠ a i := by
      rintro rfl
      simp [inj.eq_iff,d,out i (by simp)] at h
    simp [B,border,ne]

end
end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports

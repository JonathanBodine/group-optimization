import GeneralDeltaChallenges.TransferTables
import GeneralDeltaIP.Correction.Results

/-!
# Passing from a binary side to a table of transfers

On an ordinary side a label is recorded in the quotient. On a
reserved side only the linear high motions are advertised.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}
  (M : Motion A m J) (H : AddSubgroup G) (exc : Prop)

def quote : Transfer →+ Tag (G ⧸ H) :=
  ((QuotientAddGroup.mk' H).comp ((AddMonoidHom.fst G ℤ).comp M.price)).prod
    ((AddMonoidHom.snd G ℤ).comp M.price)

def Choice (t : Transfer) (a : Tag (G ⧸ H)) : Prop :=
  Tiny t ∧ (∃ x, A.Attains t x a.2 ∧ (QuotientAddGroup.mk' H) x = a.1) ∧
    (exc → t ∈ M.space ∧ a = quote M H t)

theorem pure_choice {t : Transfer} (mem : t ∈ M.space) (tiny : Tiny t) :
    Choice M H exc t (quote M H t) :=
  ⟨tiny, ⟨_, M.linear t mem (fun i ↦ (tiny i).trans (by omega)), rfl⟩, fun _ ↦ ⟨mem,rfl⟩⟩

theorem private_zero {x : G} (hx : x ∈ H) : (QuotientAddGroup.mk' H) x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr hx

theorem private_add {x y z : G} (h : x+y-z ∈ H) :
    QuotientAddGroup.mk' H z = QuotientAddGroup.mk' H x + QuotientAddGroup.mk' H y := by
  have zero := private_zero H h
  rw [map_sub, map_add] at zero
  exact (sub_eq_zero.mp zero).symm

variable (quiet : A.Quiet) (ordinary : ¬exc → A.privateGroup ≤ H)

include quiet ordinary in
theorem zero_only (a) (h : Choice M H exc 0 a) : a = 0 := by
  by_cases ex : exc
  · simpa using (h.2.2 ex).2
  obtain ⟨x,⟨u,hu,zero,lab,val⟩,he⟩ := h.2.1
  apply Prod.ext
  · rw [← he, ← lab]
    exact private_zero H ((ordinary ex) (hu.positive.private_label zero))
  · exact val.symm.trans (quiet u hu.positive zero)

include quiet ordinary in
theorem combine {s t a b} (ha : Choice M H exc s a) (hb : Choice M H exc t b)
    (small : Tiny (s+t)) : Choice M H exc (s+t) (a+b) := by
  by_cases ex : exc
  · obtain ⟨hs,rfl⟩ := ha.2.2 ex
    obtain ⟨ht,rfl⟩ := hb.2.2 ex
    rw [← map_add]
    exact pure_choice M H exc (M.space.add_mem hs ht) small
  obtain ⟨x,hx,px⟩ := ha.2.1
  obtain ⟨y,hy,py⟩ := hb.2.1
  obtain ⟨z,hz,h⟩ := hx.add_tiny hy quiet small
  refine ⟨small, ⟨z, hz, ?_⟩, fun e ↦ (ex e).elim⟩
  rw [private_add H (ordinary ex h), px, py]
  rfl

include quiet in
theorem finite_choice [Fintype G] (t : Transfer) :
    Set.Finite {a | Choice M H exc t a} := by
  let S := {a | Choice M H exc t a}
  have ex (a : S) : ∃ u, A.Lift u ∧ u ∘ A.σ = t ∧ A.value u = a.val.2 := by
    obtain ⟨_,⟨u,hu,eq,_,val⟩,_⟩ := a.property.2.1
    exact ⟨u,hu,eq,val⟩
  choose u hu eq val using ex
  let f : S → (G ⧸ H) × (↥A.F → Bool) :=
    fun a ↦ (a.val.1, fun i ↦ decide (u a i.val = 1))
  change Finite S
  apply Finite.of_injective f
  intro a b e
  have he (i) (hi : i ∈ A.F) : u a i = u b i := by
    have same := congrFun (congrArg Prod.snd e) ⟨i,hi⟩
    simp [f] at same
    have := (hu a).bits i hi
    have := (hu b).bits i hi
    omega
  have pos : A.Positive (u a - u b) := by
    refine ⟨by rw [mulVec_sub, (hu a).ker, (hu b).ker, sub_self], ?_, ?_⟩
    · intro i hi
      simp [he i hi]
    · intro i hi
      simp [(hu a).pins i hi, (hu b).pins i hi]
  have vz := quiet _ pos (by
    change u a ∘ A.σ - u b ∘ A.σ = 0
    rw [eq, eq, sub_self])
  rw [map_sub, val, val] at vz
  have first := congrArg Prod.fst e
  exact Subtype.ext (Prod.ext first (sub_eq_zero.mp vz))

def table [Fintype G] (quiet : A.Quiet) (ordinary : ¬exc → A.privateGroup ≤ H) :
    TransferTable (G ⧸ H) where
  allow := Choice M H exc
  high := M.space
  price := quote M H
  zero := by simpa using pure_choice M H exc (M.space.zero_mem) (by simp [Tiny])
  trivial := zero_only M H exc quiet ordinary
  small := fun _ _ h ↦ h.1
  balanced := by
    rintro t a ⟨_,⟨_,⟨x,hx,rfl,_⟩,_⟩,_⟩
    exact A.balance x hx.ker
  add := fun _ _ _ _ ↦ combine M H exc quiet ordinary
  pure := fun _ ↦ pure_choice M H exc
  finite := finite_choice M H exc quiet

end GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

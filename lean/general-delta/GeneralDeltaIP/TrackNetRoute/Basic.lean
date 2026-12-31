import GeneralDeltaChallenges.TrackNetRoute

/-! # From a connected detour to its sequence of track roles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem steps : Steps := by
  intro R C S T K n A L U D x y h
  let w := stepRole L U D x y
  let good := Relation.ReflTransGen (touch w) (.inl false)
  let seen : Node K C n → Prop := Sum.elim (fun z ↦ good (.inr z.1))
    (fun c ↦ ∃ u, good u ∧ w u c)
  have start : seen (.inr x) := ⟨.inl false, Relation.ReflTransGen.refl, rfl⟩
  have next : ∀ u v, link (net L U) D u v → seen u → seen v := by
    rintro (⟨a,i⟩ | c) (⟨b,j⟩ | d) ⟨hu,hv,e⟩ got
    · change good (.inr a) at got
      change good (.inr b)
      exact (show a = b from e.2.1) ▸ got
    · obtain ⟨use,contact,eq⟩ := (show leg L U a i d from e)
      exact ⟨.inr a,got,use,contact,hv,eq ▸ (show point a i ∈ D from hu)⟩
    · obtain ⟨use,contact,eq⟩ := (show leg L U b j c from e)
      obtain ⟨u,arrives,edge⟩ := (show ∃ u, good u ∧ w u c from got)
      have leg' : w (.inr b) c := ⟨use,contact,hu,eq ▸ (show point b j ∈ D from hv)⟩
      exact Relation.ReflTransGen.tail arrives ⟨c,edge,leg'⟩
    · exact False.elim e
  have visit (u) (path : Relation.ReflTransGen (link (net L U) D) (.inr x) u) : seen u := by
    induction path with
    | refl => exact start
    | tail _ e ih => exact next _ _ e ih
  obtain ⟨u,done,edge⟩ := (show ∃ u, good u ∧ w u y from visit _ h.2.2)
  exact Relation.ReflTransGen.tail done ⟨y,edge,rfl⟩

end GroupOptimization.GeneralDeltaIP.TrackNet

import GeneralDeltaChallenges.SignalRoute
import GeneralDeltaIP.SignalCopy.Results

/-! # Routing through a common set of stored positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

theorem bridge : Bridge := by
  intro R C S T _ _ P o I p q r f g ef eg first last unused
  let F : Rule R T := fun _ _ a b ↦ b = a ∘ f
  let G : Rule R T := fun _ _ a b ↦ a = b ∘ g
  let U : Set R := (Set.range r)ᶜ
  have middle := freeRows P o U true (fun _ ↦ unused)
  have start : uniqueMid F (free U) :=
    fun _ _ _ _ _ _ hc _ hd _ ↦ Eq.trans hc (Eq.symm hd)
  have stop : uniqueMid (composite F (free U)) G :=
    fun _ _ _ _ _ _ _ hc _ hd ↦ Eq.trans hc (Eq.symm hd)
  have both := compose P o _ G _ false (compose P o F (free U) false true ef.1 middle start)
    eg.2 stop
  refine rewriteRule P o _ _ _ _ both (fun e ↦ e) ?_
  intro x z a b
  constructor
  · rintro ⟨d,⟨c,hc,hd⟩,out⟩ i
    change c = a ∘ f at hc
    change d = b ∘ g at out
    have eq := hd (r i) (fun h ↦ h (Set.mem_range_self i))
    rw [out,hc,Function.comp_apply,Function.comp_apply,first,last] at eq
    exact eq.symm
  intro agrees
  refine ⟨b ∘ g,⟨a ∘ f,rfl,?_⟩,rfl⟩
  intro v hv
  obtain ⟨i,rfl⟩ := (show v ∈ Set.range r from not_not.mp hv)
  rw [Function.comp_apply,Function.comp_apply,first,last]
  exact (agrees i).symm

theorem route_of_pack (push : Pack) : Route := by
  intro C S T _ n k P o p q line size hp hq
  obtain ⟨f,ef,first⟩ := push P o size.le p line hp
  obtain ⟨g,eg,last⟩ := push P o size.le q line hq
  apply bridge P o p q (Fin.castLE size.le) f g ef eg first last
  refine ⟨⟨k,size⟩,?_⟩
  rintro ⟨i,eq⟩
  have same : i.val = k := congrArg Fin.val eq
  exact i.isLt.ne same

end GroupOptimization.GeneralDeltaIP.Signal

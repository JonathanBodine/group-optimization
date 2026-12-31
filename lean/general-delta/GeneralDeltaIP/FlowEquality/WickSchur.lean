import GeneralDeltaIP.FlowEquality.WickSwap

/-! # Elimination along arbitrary Lagrange multipliers using the pairing expansion -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {V K : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K}

private abbrev form (B : V →ₗ[K] V →ₗ[K] K) := fun x y ↦ B x y

theorem repeat_zero (sk : Skew (form B)) (x : V) (L : List V) (hx : x ∈ L) :
    pf (form B) (x :: L) = 0 := by
  obtain ⟨M,N,rfl⟩ := List.append_of_mem hx
  have adj := swap sk M x x N
  have eq : pf (form B) (M ++ x :: x :: N) = 0 :=
    (mul_eq_zero.mp (show (2 : K) * pf (form B) (M ++ x :: x :: N) = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp adj)).resolve_left two_ne_zero
  rw [shift sk x M (x :: N)] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

omit [CharZero K] in
theorem linear (B : V →ₗ[K] V →ₗ[K] K) (x y : V) (c : K) (L : List V) :
    pf (form B) ((x+c • y) :: L) =
    pf (form B) (x :: L) + c * pf (form B) (y :: L) := by
  rw [pf_cons,pf_cons _ x,pf_cons _ y,← contract_left]
  congr 1
  funext v
  simp [form]

theorem kill_span (sk : Skew (form B)) {x : V} (L : List V)
    (mem : x ∈ Submodule.span K {y | y ∈ L}) : pf (form B) (x :: L) = 0 := by
  induction mem using Submodule.span_induction with
  | mem x hx => exact repeat_zero sk x L hx
  | zero =>
    rw [pf_cons]
    exact contract_zero _ _ _ fun y _ ↦ by simp [form]
  | add x y _ _ hx hy => simpa [hx,hy] using linear B x y 1 L
  | smul c x _ hx =>
    have zero : pf (form B) (0 :: L) = 0 := by
      rw [pf_cons]
      exact contract_zero _ _ _ fun y _ ↦ by simp [form]
    simpa [hx,zero] using linear B 0 x c L

theorem subtract_span (sk : Skew (form B)) (x y : V) (L M : List V)
    (mem : x - y ∈ Submodule.span K {z | z ∈ M}) :
    pf (form B) (L ++ x :: M) = pf (form B) (L ++ y :: M) := by
  have mem' : x - y ∈ Submodule.span K {z | z ∈ L ++ M} :=
    Submodule.span_mono (fun _ h ↦ List.mem_append_right _ h) mem
  have eq : pf (form B) (x :: (L ++ M)) = pf (form B) (y :: (L ++ M)) := by
    simpa [kill_span sk _ mem'] using linear B y (x-y) 1 (L ++ M)
  rw [shift sk,shift sk y,eq]

theorem wickSchur : WickSchur := by
  intro K V _ _ _ _ B sk L M sub orth
  rw [← wickProduct _ _ _ orth]
  have replace (U : List V) (M : List (V × V))
      (h : ∀ p ∈ M, p.1 - p.2 ∈ Submodule.span K {x | x ∈ L}) :
      pf (form B) (U ++ (M.map Prod.fst ++ L)) = pf (form B) (U ++ (M.map Prod.snd ++ L)) := by
    induction M generalizing U with
    | nil => rfl
    | cons p M ih =>
      simp only [List.map_cons,List.cons_append]
      rw [subtract_span sk p.1 p.2 U _ (Submodule.span_mono
        (fun _ hz ↦ List.mem_append_right _ hz) (h p (by simp)))]
      simpa using ih (U ++ [p.2]) (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
  exact replace [] M sub

end GroupOptimization.GeneralDeltaIP.Flow.Wick

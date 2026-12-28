import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TaylorSlotPower
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Truncation of the outer order of the inner-binned formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}


open scoped ContDiff

/-- Scale the slot `t₀` of a slot vector by `c`, leaving the other slots unchanged. -/
private def scaleSlot {p : ℕ} (t₀ : Fin p) (c : ℂ) (v : Fin p → ℂ) : Fin p → ℂ :=
  fun t => if t = t₀ then c * v t else v t

private lemma scaleSlot_add {p : ℕ} (t₀ : Fin p) (c : ℂ) (v w : Fin p → ℂ) :
    scaleSlot t₀ c (v + w) = scaleSlot t₀ c v + scaleSlot t₀ c w := by
  funext t
  simp only [scaleSlot, Pi.add_apply]
  split_ifs <;> ring

private lemma scaleSlot_smul {p : ℕ} (t₀ : Fin p) (c r : ℂ) (v : Fin p → ℂ) :
    scaleSlot t₀ c (r • v) = r • scaleSlot t₀ c v := by
  funext t
  simp only [scaleSlot, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma scaleSlot_inv_scaleSlot {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : c ≠ 0)
    (v : Fin p → ℂ) : scaleSlot t₀ c⁻¹ (scaleSlot t₀ c v) = v := by
  funext t
  by_cases h : t = t₀
  · subst h
    simp [scaleSlot, hc]
  · simp [scaleSlot, h]

private lemma scaleSlot_scaleSlot_inv {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : c ≠ 0)
    (v : Fin p → ℂ) : scaleSlot t₀ c (scaleSlot t₀ c⁻¹ v) = v := by
  funext t
  by_cases h : t = t₀
  · subst h
    simp [scaleSlot, hc]
  · simp [scaleSlot, h]

private lemma scaleSlot_single {p : ℕ} (t₀ t : Fin p) (c : ℂ) :
    scaleSlot t₀ c (Pi.single t 1) = (if t = t₀ then c else 1) • Pi.single t 1 := by
  funext s
  by_cases hs : s = t
  · subst hs
    by_cases ht : s = t₀
    · simp [scaleSlot, ht]
    · simp [scaleSlot]
  · simp [scaleSlot, Pi.single_apply, hs]

/-- Linear equivalence scaling one slot of the small arguments by a nonzero scalar. -/
private lemma exists_scaleSlot_equiv {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : c ≠ 0) :
    ∃ L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) ≃L[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)),
      ∀ x, L x = (scaleSlot t₀ c x.1, x.2) := by
  let e : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) ≃ₗ[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)) :=
    { toFun := fun x => (scaleSlot t₀ c x.1, x.2)
      invFun := fun x => (scaleSlot t₀ c⁻¹ x.1, x.2)
      map_add' := fun x y => by simp [scaleSlot_add]
      map_smul' := fun r x => by simp [scaleSlot_smul]
      left_inv := fun x => by simp [scaleSlot_inv_scaleSlot t₀ hc]
      right_inv := fun x => by simp [scaleSlot_scaleSlot_inv t₀ hc] }
  exact ⟨e.toContinuousLinearEquiv, fun x => rfl⟩

private lemma list_sum_finRange_local {p : ℕ} (f : Fin p → ℕ) :
    ((List.finRange p).map f).sum = ∑ i, f i := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

private lemma multiIndexList_count_local {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [list_sum_finRange_local]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_) (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

/-- The product of the scaling factors over the list of directions of a multi-index. -/
private lemma prod_ite_get_eq_pow {p : ℕ} (t₀ : Fin p) (c : ℂ) :
    ∀ L : List (Fin p), ∏ i : Fin L.length, (if L.get i = t₀ then c else 1) = c ^ L.count t₀
  | [] => by simp
  | a :: L => by
    show ∏ i : Fin (L.length + 1), (if (a :: L).get i = t₀ then c else 1) =
      c ^ (a :: L).count t₀
    rw [Fin.prod_univ_succ]
    show (if a = t₀ then c else 1) *
        ∏ i : Fin L.length, (if L.get i = t₀ then c else 1) = c ^ (a :: L).count t₀
    rw [prod_ite_get_eq_pow t₀ c L, List.count_cons]
    by_cases h : a = t₀ <;> simp [h, pow_succ, mul_comm]

/-- Taylor coefficients are additive over a finite sum of functions analytic at the point. -/
private lemma smallTaylorCoeffParam_sum_range {p : ℕ} (s : Finset ℕ)
    (f : ℕ → (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (han : ∀ i ∈ s, AnalyticAt ℂ (f i) y) :
    smallTaylorCoeffParam (fun z => ∑ i ∈ s, f i z) y β =
      ∑ i ∈ s, smallTaylorCoeffParam (f i) y β := by
  classical
  unfold smallTaylorCoeffParam
  have hcont : ∀ i ∈ s, ContDiffAt ℂ (multiIndexList β).length (f i) y := by
    intro i hi
    exact (han i hi).contDiffAt.of_le (m := (multiIndexList β).length) le_top
  rw [iteratedFDeriv_fun_sum_apply hcont]
  simp only [sum_apply]
  rw [Finset.sum_div]

/-- Scaling one slot by `c` multiplies the Taylor coefficient of multi-index `β` by `c ^ β t₀`
at a point whose `t₀`-slot vanishes. -/
private theorem smallTaylorCoeffParam_scaleSlot {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : c ≠ 0)
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 t₀ = 0) (β : Fin p → ℕ) :
    smallTaylorCoeffParam (fun y => f (scaleSlot t₀ c y.1, y.2)) y₀ β =
      c ^ (β t₀) * smallTaylorCoeffParam f y₀ β := by
  classical
  obtain ⟨L, hL⟩ := exists_scaleSlot_equiv (n := n) t₀ hc
  have hfun : (fun y => f (scaleSlot t₀ c y.1, y.2)) = fun y => f (L y) := by
    funext y
    rw [hL]
  have hLy₀ : L y₀ = y₀ := by
    rw [hL]
    refine Prod.ext ?_ rfl
    funext t
    by_cases h : t = t₀
    · subst h
      simp [scaleSlot, hy₀]
    · simp [scaleSlot, h]
  have hcomp := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (mem_univ (L y₀)) (multiIndexList β).length
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hcomp
  rw [hLy₀] at hcomp
  have hLv : ∀ t : Fin p, L ((Pi.single t 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) =
      (if t = t₀ then c else 1) • ((Pi.single t 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) := by
    intro t
    rw [hL, scaleSlot_single, Prod.smul_mk, smul_zero]
  unfold smallTaylorCoeffParam
  rw [hfun]
  have hL1 : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀ =
      (iteratedFDeriv ℂ (multiIndexList β).length f y₀).compContinuousLinearMap
        fun _ => (L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ]
          ((Fin p → ℂ) × (ℂ × ComplexSpace n))) := hcomp
  set M := iteratedFDeriv ℂ (multiIndexList β).length f y₀ with hM
  set dirs : Fin (multiIndexList β).length → (Fin p → ℂ) × (ℂ × ComplexSpace n) :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))
    with hdirs
  have hmain : (M.compContinuousLinearMap fun _ => (L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ]
      ((Fin p → ℂ) × (ℂ × ComplexSpace n)))) dirs = c ^ (β t₀) * M dirs := by
    calc (M.compContinuousLinearMap fun _ => (L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ]
          ((Fin p → ℂ) × (ℂ × ComplexSpace n)))) dirs
        = M (fun i => (L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ]
          ((Fin p → ℂ) × (ℂ × ComplexSpace n))) (dirs i)) := rfl
      _ = M (fun i => (if (multiIndexList β).get i = t₀ then c else 1) • dirs i) :=
          congrArg M (funext fun i => hLv ((multiIndexList β).get i))
      _ = (∏ i, (if (multiIndexList β).get i = t₀ then c else 1)) • M dirs :=
          M.map_smul_univ _ _
      _ = c ^ (β t₀) * M dirs := by
          rw [prod_ite_get_eq_pow, multiIndexList_count_local, smul_eq_mul]
  rw [hL1, hmain, mul_div_assoc]


/-- Multiplying a function analytic at the point by a constant multiplies its Taylor coefficients. -/
private lemma smallTaylorCoeffParam_const_mul {p : ℕ} (a : ℂ)
    (g : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hg : AnalyticAt ℂ g y₀) (β : Fin p → ℕ) :
    smallTaylorCoeffParam (fun y => a * g y) y₀ β = a * smallTaylorCoeffParam g y₀ β := by
  have hfun : (fun y => a * g y) = a • g := by
    funext y
    simp [smul_eq_mul]
  unfold smallTaylorCoeffParam
  rw [hfun, iteratedFDeriv_const_smul_apply
    (hg.contDiffAt.of_le (m := (multiIndexList β).length) le_top)]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The slot-scaling map is analytic. -/
private lemma analyticAt_scaleSlot_map {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : c ≠ 0)
    (z : (Fin p → ℂ) × (ℂ × ComplexSpace n)) :
    AnalyticAt ℂ (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => (scaleSlot t₀ c y.1, y.2)) z := by
  obtain ⟨L, hL⟩ := exists_scaleSlot_equiv (n := n) t₀ hc
  have hfun : (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => (scaleSlot t₀ c y.1, y.2)) =
      fun y => L y := funext fun y => (hL y).symm
  rw [hfun]
  exact L.toContinuousLinearMap.analyticAt z

/-- Scaling one slot of a vector by a scalar of norm at most one does not increase the norm. -/
private lemma norm_scaleSlot_le {p : ℕ} (t₀ : Fin p) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (v : Fin p → ℂ) : ‖scaleSlot t₀ c v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun t => ?_
  by_cases h : t = t₀
  · have hval : scaleSlot t₀ c v t = c * v t := by simp [scaleSlot, h]
    rw [hval, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (norm_le_pi_norm v t)
  · have hval : scaleSlot t₀ c v t = v t := by simp [scaleSlot, h]
    rw [hval]
    exact norm_le_pi_norm v t

/-- Taylor coefficients of `y_{t₀}^N φ(y)` of a multi-index `β` with `β t₀ < N` vanish at a point
whose `t₀`-slot is zero, when `φ` is analytic on a polydisc about that point.

Proof: scaling the slot `t₀` by `c` multiplies the coefficient by `c ^ β t₀` and turns the function
into `c ^ N` times a function `g_c` of the same type. The Cauchy estimate bounds the coefficients of
`g_c` uniformly for `‖c‖ ≤ 1`, so `|A| ≤ |c| ^ (N - β t₀) C` for all small `c`, and `A = 0`. -/
private theorem smallTaylorCoeffParam_slot_pow_mul_vanish {p : ℕ}
    (φ : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (t₀ : Fin p) (N : ℕ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 t₀ = 0) {r : ℝ} (hr : 0 < r)
    (hφ : ∀ v : Fin p → ℂ, ‖v‖ ≤ r → AnalyticAt ℂ φ (y₀.1 + v, y₀.2))
    (β : Fin p → ℕ) (hβ : β t₀ < N) :
    smallTaylorCoeffParam (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => y.1 t₀ ^ N * φ y) y₀ β
      = 0 := by
  classical
  set A := smallTaylorCoeffParam
    (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => y.1 t₀ ^ N * φ y) y₀ β with hA
  -- a bound for `φ` on the closed polydisc
  have hcont : ContinuousOn (fun v : Fin p → ℂ => φ (y₀.1 + v, y₀.2))
      (Metric.closedBall 0 r) := by
    intro v hv
    have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hc : ContinuousAt (fun w : Fin p → ℂ => (y₀.1 + w, y₀.2)) v :=
      ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt
    have hφc : ContinuousAt φ ((fun w : Fin p → ℂ => (y₀.1 + w, y₀.2)) v) :=
      (hφ v hv').continuousAt
    exact (ContinuousAt.comp (f := fun w : Fin p → ℂ =>
      ((y₀.1 + w, y₀.2) : (Fin p → ℂ) × (ℂ × ComplexSpace n))) (x := v) hφc hc).continuousWithinAt
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_closedBall (0 : Fin p → ℂ) r).exists_bound_of_continuousOn hcont
  have hMφ' : ∀ v : Fin p → ℂ, ‖v‖ ≤ r → ‖φ (y₀.1 + v, y₀.2)‖ ≤ Mφ := fun v hv =>
    hMφ v (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)
  -- the scaled points
  have hslot : ∀ (c : ℂ) (v : Fin p → ℂ),
      scaleSlot t₀ c (y₀.1 + v) = y₀.1 + scaleSlot t₀ c v := by
    intro c v
    funext t
    by_cases h : t = t₀
    · subst h
      simp [scaleSlot, hy₀]
    · simp [scaleSlot, h]
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (r ^ N * Mφ) * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) /
      r ^ (∑ t, β t) := ⟨_, rfl⟩
  -- the Taylor coefficients of the scaled functions are bounded uniformly in the scalar
  have hana' : ∀ c : ℂ, c ≠ 0 → ‖c‖ ≤ 1 → ∀ v : Fin p → ℂ, ‖v‖ ≤ r →
      AnalyticAt ℂ (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
        (y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2)) (y₀.1 + v, y₀.2) := by
    intro c hc hc1 v hv
    have hfst : AnalyticAt ℂ (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => y.1 t₀)
        (y₀.1 + v, y₀.2) :=
      analyticAt_comp_of (analyticAt_fst (p := (y₀.1 + v, y₀.2)))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t₀).analyticAt
          (y₀.1 + v))
    have hz : AnalyticAt ℂ φ (scaleSlot t₀ c (y₀.1 + v), y₀.2) := by
      rw [hslot]
      exact hφ _ ((norm_scaleSlot_le t₀ hc1 v).trans hv)
    have hz' : AnalyticAt ℂ φ ((fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
        (scaleSlot t₀ c y.1, y.2)) (y₀.1 + v, y₀.2)) := hz
    exact (hfst.pow N).mul (AnalyticAt.comp (f := fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
        (scaleSlot t₀ c y.1, y.2)) (x := (y₀.1 + v, y₀.2)) hz'
      (analyticAt_scaleSlot_map t₀ hc (y₀.1 + v, y₀.2)))
  have hbound : ∀ c : ℂ, c ≠ 0 → ‖c‖ ≤ 1 →
      ‖smallTaylorCoeffParam
        (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
          (y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2)) y₀ β‖ ≤ K0 := by
    intro c hc hc1
    have hM : ∀ v : Fin p → ℂ, ‖v‖ ≤ r →
        ‖(fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
            (y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2)) (y₀.1 + v, y₀.2)‖ ≤ r ^ N * Mφ := by
      intro v hv
      have hvt : ‖(y₀.1 + v) t₀‖ ≤ r := by
        rw [Pi.add_apply, hy₀, zero_add]
        exact (norm_le_pi_norm v t₀).trans hv
      show ‖((y₀.1 + v) t₀) ^ N * φ (scaleSlot t₀ c (y₀.1 + v), y₀.2)‖ ≤ r ^ N * Mφ
      rw [hslot, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hvt N)
        (hMφ' _ ((norm_scaleSlot_le t₀ hc1 v).trans hv)) (norm_nonneg _)
        (pow_nonneg hr.le N)
    rw [hK0]
    exact norm_smallTaylorCoeffParam_le
      (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => (y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2))
      y₀ (fun _ => True) hr
      (fun v _ hv => hana' c hc hc1 v hv) (fun v _ hv => hM v hv) β (fun t ht => absurd trivial ht)
  -- the relation between the coefficient `A` and the scaled coefficients
  have hscale : ∀ c : ℂ, c ≠ 0 → ‖c‖ ≤ 1 →
      c ^ (β t₀) * A = c ^ N * smallTaylorCoeffParam
        (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
          (y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2)) y₀ β := by
    intro c hc hc1
    have h1 := smallTaylorCoeffParam_scaleSlot t₀ hc
      (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => y.1 t₀ ^ N * φ y) y₀ hy₀ β
    have hfun : (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
        (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => y.1 t₀ ^ N * φ y)
          (scaleSlot t₀ c y.1, y.2)) =
        fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
          c ^ N * ((y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2)) := by
      funext y
      have hs : scaleSlot t₀ c y.1 t₀ = c * y.1 t₀ := by simp [scaleSlot]
      show (scaleSlot t₀ c y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2) =
        c ^ N * ((y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2))
      rw [hs, mul_pow]
      ring
    have hana0 : AnalyticAt ℂ (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
        (y.1 t₀) ^ N * φ (scaleSlot t₀ c y.1, y.2)) y₀ := by
      have := hana' c hc hc1 0 (by simpa using hr.le)
      simpa [add_zero] using this
    rw [hfun, smallTaylorCoeffParam_const_mul (c ^ N) _ y₀ hana0 β] at h1
    rw [hA, ← h1]
  -- conclude `A = 0`: `‖A‖ ≤ t K0` for every `t ∈ (0, 1]`
  have hK0nn : 0 ≤ K0 := le_trans (norm_nonneg _) (hbound 1 one_ne_zero (by simp))
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖A‖ ≤ t * K0 := by
    intro t ht0 ht1
    have hct : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hct1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact ht1
    have h := hscale (t : ℂ) hct hct1
    have hΓ := hbound (t : ℂ) hct hct1
    have hn := congrArg norm h
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le] at hn
    have hN : t ^ N ≤ t ^ (β t₀ + 1) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have htb : 0 < t ^ (β t₀) := pow_pos ht0 _
    refine le_of_mul_le_mul_left ?_ htb
    calc t ^ (β t₀) * ‖A‖ = t ^ N * ‖smallTaylorCoeffParam
          (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) =>
            (y.1 t₀) ^ N * φ (scaleSlot t₀ (t : ℂ) y.1, y.2)) y₀ β‖ := hn
      _ ≤ t ^ N * K0 := mul_le_mul_of_nonneg_left hΓ (pow_nonneg ht0.le _)
      _ ≤ t ^ (β t₀ + 1) * K0 := mul_le_mul_of_nonneg_right hN hK0nn
      _ = t ^ (β t₀) * (t * K0) := by ring
  have hA0 : ‖A‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hK1 : 0 < K0 + 1 := by linarith
    set t := min 1 (‖A‖ / (K0 + 1)) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos hK1)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ ‖A‖ / (K0 + 1) := min_le_right _ _
    have h3 : t * (K0 + 1) ≤ ‖A‖ := (le_div_iff₀ hK1).1 ht2
    have h4 := key t ht0 ht1
    nlinarith
  exact norm_eq_zero.1 hA0


/-- The summand of outer index `r` in the inner-binned formal kernel. -/
private def innerTerm (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (r : ℕ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun y =>
  largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
    ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
      chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
        invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ q

/-- The cofactor of `y_{h_Q}^{X.denominator * r}` in `innerTerm`. -/
private def innerPhi (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (r : ℕ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun y =>
  largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
    ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
      chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
        (1 + additiveThetaQ hmodel G (y.1, y.2.2))⁻¹ ^ r * invClockInner X G (y.1, y.2.2) ^ q

private lemma additivePrefix_innerFormalKernel_eq_sum (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (B : ℕ) :
    additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p =
      fun y => ∑ r ∈ Finset.range B, innerTerm hmodel X G r₀ word sign n' π uExp vExp p r y := by
  funext y
  simp only [additivePrefix_innerFormalKernel, innerTerm, Finset.mul_sum]

private lemma innerTerm_eq_slot_pow (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (r : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :
    innerTerm hmodel X G r₀ word sign n' π uExp vExp p r y =
      y.1 (slotHQ m) ^ (X.denominator * r) *
        innerPhi hmodel X G r₀ word sign n' π uExp vExp p r y := by
  unfold innerTerm innerPhi invClockQ
  simp only [mul_pow, ← pow_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

private lemma analyticAt_innerTerm (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (r : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (innerTerm hmodel X G r₀ word sign n' π uExp vExp p r) y := by
  unfold innerTerm
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul ?_
  refine Finset.analyticAt_fun_sum _ fun q _ => ?_
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q) y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q)

private lemma analyticAt_innerPhi (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (r : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (innerPhi hmodel X G r₀ word sign n' π uExp vExp p r) y := by
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have hne : 1 + additiveThetaQ hmodel G (y.1, y.2.2) ≠ 0 :=
    Complex.slitPlane_ne_zero (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  have hu : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      (1 + additiveThetaQ hmodel G (z.1, z.2.2))⁻¹) y :=
    (analyticAt_const.add haθQ).inv hne
  unfold innerPhi
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul ?_
  refine Finset.analyticAt_fun_sum _ fun q _ => ?_
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q) y hy).mul
    (hu.pow r)).mul ((analyticAt_invClockInner hmodel X G hy).pow q)

/-- The summand of outer index `r` has vanishing Taylor coefficients of multi-index `β` at a point
with zero `h_Q`-slot whenever `β h_Q < X.denominator * r`. -/
private lemma smallTaylorCoeffParam_innerTerm_eq_zero (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (r : ℕ)
    (y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 (slotHQ m) = 0)
    (hroom : (y₀.1, y₀.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (β : Fin (5 + 6 * m) → ℕ) (hβ : β (slotHQ m) < X.denominator * r) :
    smallTaylorCoeffParam (innerTerm hmodel X G r₀ word sign n' π uExp vExp p r) y₀ β = 0 := by
  have hU : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
    have hproj : Continuous
        (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage hproj
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y₀ hroom
  have hfun : innerTerm hmodel X G r₀ word sign n' π uExp vExp p r =
      fun y => y.1 (slotHQ m) ^ (X.denominator * r) *
        innerPhi hmodel X G r₀ word sign n' π uExp vExp p r y :=
    funext fun y => innerTerm_eq_slot_pow hmodel X G r₀ word sign n' π uExp vExp p r y
  rw [hfun]
  refine smallTaylorCoeffParam_slot_pow_mul_vanish
    (innerPhi hmodel X G r₀ word sign n' π uExp vExp p r) (slotHQ m) (X.denominator * r) y₀ hy₀
    (r := ε / 2) (by positivity) ?_ β hβ
  intro v hv
  have hvε : ‖v‖ < ε := by linarith
  have hmem : (y₀.1 + v, y₀.2) ∈ Metric.ball y₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
    exact max_lt hvε hε
  have hy : ((y₀.1 + v, y₀.2).1, (y₀.1 + v, y₀.2).2.2) ∈ additiveGeomWideRoom hmodel X G :=
    hball hmem
  exact analyticAt_innerPhi hmodel X G r₀ word sign n' π uExp vExp p r hy

/-- Moving the outer truncation from `B` to `B' ≥ B` does not change the Taylor coefficient of
multi-index `β` when `β h_Q < B`. -/
private lemma smallTaylorCoeffParam_kernel_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (p : ℤ) (B B' : ℕ) (hBB : B ≤ B')
    (y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : y₀.1 (slotHQ m) = 0)
    (hroom : (y₀.1, y₀.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (β : Fin (5 + 6 * m) → ℕ) (hβB : β (slotHQ m) < B) :
    smallTaylorCoeffParam (fun y => ∑ r ∈ Finset.range B', innerTerm hmodel X G r₀ word sign n' π
        uExp vExp p r y) y₀ β =
      smallTaylorCoeffParam (fun y => ∑ r ∈ Finset.range B, innerTerm hmodel X G r₀ word sign n' π
        uExp vExp p r y) y₀ β := by
  rw [smallTaylorCoeffParam_sum_range _ _ y₀ β
      (fun r _ => analyticAt_innerTerm hmodel X G r₀ word sign n' π uExp vExp p r hroom),
    smallTaylorCoeffParam_sum_range _ _ y₀ β
      (fun r _ => analyticAt_innerTerm hmodel X G r₀ word sign n' π uExp vExp p r hroom),
    ← Finset.sum_range_add_sum_Ico (fun r => smallTaylorCoeffParam
      (innerTerm hmodel X G r₀ word sign n' π uExp vExp p r) y₀ β) hBB]
  rw [Finset.sum_eq_zero (s := Finset.Ico B B') (fun r hr => ?_), add_zero]
  rw [Finset.mem_Ico] at hr
  refine smallTaylorCoeffParam_innerTerm_eq_zero hmodel X G r₀ word sign n' π uExp vExp p r y₀
    hy₀ hroom β (lt_of_lt_of_le hβB (le_trans hr.1 ?_))
  exact Nat.le_mul_of_pos_left r X.denominator_pos

/-- For a matched multi-index, the `h_Q`-degree is below the matching bound of the outer lead. -/
private lemma matched_slotHQ_lt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) (hj : j ≤ m)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (γ : Space j) (β : Fin (5 + 6 * m) → ℕ)
    (hβ : (additiveGeomPresentation hmodel X G).Matches j hj γ β) :
    β (slotHQ m) < matchesBoundAux (additiveGeomPresentation hmodel X G) j hj γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) := by
  have hFi : 0 < exponentOfCoordinates m (F.coefficient (additiveOuterLeadNode hmodel G)) :=
    (outerLead_coeff_pos_local hmodel G).1
  have hd : (0 : ℝ) < 1 / (X.denominator : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hHQexp : additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp]
  have hsc := smul_pos_of_pos_local hd hFi
  have hpos := flagFirstIndex_pos_local hFi
  have hcount : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hsum := sum_matched_lt_matchesBoundAux (additiveGeomPresentation hmodel X G) hcount j hj γ
    hβ (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) hs {slotHQ m}
    (Finset.singleton_nonempty _)
    ((1 / (X.denominator : ℝ)) *
      F.coefficient (additiveOuterLeadNode hmodel G)
        ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)),
          flagFirstIndex_lt_of_pos_local hFi⟩)
    (mul_pos hd hpos)
    (by
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      refine ⟨?_, ?_⟩
      · show flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) = _
        rw [hHQexp, hsc.2]
      · show additiveGeomExponent hmodel X G (slotHQ m) _ = _
        rw [hHQexp]
        simp [Pi.smul_apply, smul_eq_mul])
  rw [Finset.sum_singleton] at hsum
  exact hsum

/-- After `σ(i)`, the parameterized extraction of the inner-binned formal kernel does not depend on its outer
truncation order once the order exceeds the degree bound of the matched multi-indices at `σ(i)`.

Proof sketch: as `paramExtract_additiveFormalInner_truncation` (`P5Truncation.lean`) for the outer order only: the two
kernels (`additivePrefix_innerFormalKernel`, `Pending/PrefixWeightedScale.lean:1200`) differ by the terms with
`r ≥ min B₁ B₂`, each `y_{hQ}^{d r} · φ` (`invClockQ y = y_{hQ}^d (1 + Θ_Q)⁻¹`, `slotHQ m`) with `φ` analytic on the
wide room; the slot `hQ` has first index `s < j'`, so it vanishes at the point and matched multi-indices have
`β hQ < matchesBoundAux … (s + 1) ≤ min B₁ B₂ ≤ d r` (`sum_matched_lt_matchesBoundAux` with `S := {slotHQ m}`,
`MatchSum.lean`); `smallTaylorCoeffParam_slot_pow_mul_eq_zero` (`TaylorSlotPower.lean`) on a closed polydisc in the
open wide room. Source: `06-additive.tex:1400–1434`. -/
theorem paramExtract_additivePrefix_innerFormalKernel_truncation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p : ℤ)
    (j' : ℕ) (hj' : j' ≤ m) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j')
    (γ : Space j') (B₁ B₂ : ℕ)
    (h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₁)
    (h₂ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₂)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B₁ p) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B₂ p) qFn j' hj' γ x := by
  classical
  have hcount : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hFi : 0 < exponentOfCoordinates m (F.coefficient (additiveOuterLeadNode hmodel G)) :=
    (outerLead_coeff_pos_local hmodel G).1
  have hd : (0 : ℝ) < 1 / (X.denominator : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hHQexp : additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp]
  -- the `h_Q`-slot of the evaluation point vanishes
  have hy₀ : ((additiveGeomPresentation hmodel X G).pointAt j' x).1 (slotHQ m) = 0 := by
    have hearly : (additiveGeomPresentation hmodel X G).Early j' (slotHQ m) := by
      unfold FlagPresentation.Early
      show flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) < j'
      rw [hHQexp, (smul_pos_of_pos_local hd hFi).2]
      exact hs
    unfold FlagPresentation.pointAt
    simp [hearly]
  have hmatched : ∀ β : Fin (5 + 6 * m) → ℕ,
      (additiveGeomPresentation hmodel X G).Matches j' hj' γ β →
      β (slotHQ m) < B₁ ∧ β (slotHQ m) < B₂ := fun β hβ =>
    ⟨lt_of_lt_of_le (matched_slotHQ_lt hmodel X G j' hj' hs γ β hβ) h₁,
      lt_of_lt_of_le (matched_slotHQ_lt hmodel X G j' hj' hs γ β hβ) h₂⟩
  simp only [additivePrefix_innerFormalKernel_eq_sum]
  unfold paramExtract
  apply Finset.sum_congr rfl
  intro β hβ
  have hmatch : (additiveGeomPresentation hmodel X G).Matches j' hj' γ β :=
    (mem_matchingFinset_iff (additiveGeomPresentation hmodel X G) j' hj' γ hcount β).1 hβ
  congr 1
  rcases le_total B₁ B₂ with hB | hB
  · exact (smallTaylorCoeffParam_kernel_eq hmodel X G r₀ word sign n' π uExp vExp p B₁ B₂ hB
      (((additiveGeomPresentation hmodel X G).pointAt j' x).1, (qFn x, complexOrdinaryPart x))
      hy₀ hroom β (hmatched β hmatch).1).symm
  · exact smallTaylorCoeffParam_kernel_eq hmodel X G r₀ word sign n' π uExp vExp p B₂ B₁ hB
      (((additiveGeomPresentation hmodel X G).pointAt j' x).1, (qFn x, complexOrdinaryPart x))
      hy₀ hroom β (hmatched β hmatch).2

end Hilbert16.AdditiveA

import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialExceptionalRoomTransfer
import Hilbert16.ChartRoomContinuation.InitialSideComparisonBounds
import Hilbert16.ChartRoomContinuation.SideBarrierSlope
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Displacement of an outer side under a barrier perturbation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

/-- Beyond the first side level, the barrier has a falling secant
bounded on the owning exponential rate scale. Source: `02-flags.tex:602–630,659–697`. -/
theorem initialSetup_barrier_secant_above_level_one
    (T : Setup H) (sign : Bool) (j : Fin m) {u v : ℝ} (late : T.S0 < u)
    (height : |v| ≤ 2 / P.rate j u) (phase : th (D sign j) sign j u v ≤ Real.pi / 2)
    {a b : ℝ} (aInside : a ∈ Icc (T.lroot sign j 1 u) v) (bInside : b ∈ Icc (T.lroot sign j 1 u) v)
    (order : a ≤ b) :
    (9 / 10) * (Real.exp (P.referenceLog j u) * P.rate j u) * (b - a) ≤
      ((D sign j).barrier j T.w T.K (atHeight sign u a)).re -
        ((D sign j).barrier j T.w T.K (atHeight sign u b)).re := by
  let f := fun t => ((D sign j).barrier j T.w T.K (atHeight sign u t)).re
  let s := (9 / 10 : ℝ) * (Real.exp (P.referenceLog j u) * P.rate j u)
  change s * (b - a) ≤ f a - f b
  rcases order.eq_or_lt with same | order
  · subst b
    simp
  let θ := th (D sign j) sign j u
  let root := T.lroot sign j 1 u
  have rootSpec := T.lroot_spec sign j 1 late
  have rootPhase : 0 ≤ θ root := by
    change 0 ≤ th (D sign j) sign j u (T.lroot sign j 1 u)
    rw [rootSpec.2.2]
    exact Real.arccos_nonneg _
  have rootCos : Real.cos (θ root) = T.ε j / (2 * P.rate j u) := by
    change Real.cos (th (D sign j) sign j u (T.lroot sign j 1 u)) = _
    rw [rootSpec.2.2, Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (T.level_pos late j 1).le)
      ((T.level_le late j 1).trans (by norm_num))]
    rfl
  have speed {t : ℝ} (inside : t ∈ Icc a b) : ∃ d, HasDerivAt f d t ∧ d ≤ -s := by
    have rootLe : root ≤ t := aInside.1.trans inside.1
    have nonnegative : 0 ≤ t := rootSpec.1.le.trans rootLe
    have upper : t ≤ v := inside.2.trans bInside.2
    have tHeight : |t| ≤ 2 / P.rate j u := by
      rw [abs_of_nonneg nonnegative]
      exact upper.trans ((le_abs_self v).trans height)
    have low := (T.th_le_iff late sign le_rfl (T.abs_lroot_le sign j 1 late) tHeight).2 rootLe
    have high := ((T.th_le_iff late sign le_rfl tHeight height).2 upper).trans phase
    have cosine : Real.cos (θ t) ≤ T.ε j / (2 * P.rate j u) := by
      rw [← rootCos]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨rootPhase, low.trans (high.trans (by linarith only [Real.pi_pos]))⟩
        ⟨rootPhase.trans low, high.trans (by linarith only [Real.pi_pos])⟩ low
    simpa only [f, s, neg_mul] using
      barrier_deriv_le_neg_scale_rate (T.reg late) T.hC T.hP T.hw T.hwt
        (T.hε j).2 T.hεh (T.ε_pos j).le sign j T.hK2 T.hK4 tHeight nonnegative high cosine
  obtain ⟨x, inside, equation⟩ := exists_hasDerivAt_eq_slope f (fun t => deriv f t) order
    (fun t ht => by obtain ⟨_, derivative, _⟩ := speed ht; exact derivative.continuousAt.continuousWithinAt)
    (fun t ht => by
      obtain ⟨_, derivative, _⟩ := speed (Ioo_subset_Icc_self ht)
      rw [derivative.deriv]
      exact derivative)
  obtain ⟨d, derivative, slope⟩ := speed (Ioo_subset_Icc_self inside)
  rw [derivative.deriv] at equation
  have difference := (eq_div_iff (sub_ne_zero.mpr order.ne')).mp equation
  have product := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr order.le)
  linarith only [difference, product]

/-- A small barrier residual at a nonnegative height excludes the
part of the band inward of the first side level.
Source: `02-flags.tex:602–630`. -/
theorem initialSetup_level_one_le_of_small_barrier
    (T : Setup H) (sign : Bool) (j : Fin m) {u t e : ℝ} (late : T.S0 < u)
    (height : |t| ≤ 2 / P.rate j u) (nonnegative : 0 ≤ t)
    (residual : ((D sign j).barrier j T.w T.K (atHeight sign u t)).re ≤ e)
    (budget : e < Real.exp (P.referenceLog j u) * (T.ε j / (2 * P.rate j u)) / 2) :
    T.lroot sign j 1 u ≤ t := by
  by_contra! order
  let θ := th (D sign j) sign j u
  let root := T.lroot sign j 1 u
  have rootSpec := T.lroot_spec sign j 1 late
  have rootPhase : θ root ≤ Real.pi / 2 := by
    change th (D sign j) sign j u (T.lroot sign j 1 u) ≤ Real.pi / 2
    rw [rootSpec.2.2]
    exact (T.arccos_level_le_pi_div_two late j 1).le
  have phase := (T.th_le_iff late sign le_rfl height (T.abs_lroot_le sign j 1 late)).2 order.le
  have θnonnegative : 0 ≤ θ t := (later_phase (T.reg late) T.hw sign le_rfl height nonnegative).1
  have cosine : T.ε j / (2 * P.rate j u) ≤ Real.cos (θ t) := by
    have eq : Real.cos (θ root) = T.ε j / (2 * P.rate j u) := by
      change Real.cos (th (D sign j) sign j u (T.lroot sign j 1 u)) = _
      rw [rootSpec.2.2, Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (T.level_pos late j 1).le)
        ((T.level_le late j 1).trans (by norm_num))]
      rfl
    rw [← eq]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨θnonnegative, phase.trans (rootPhase.trans (by linarith only [Real.pi_pos]))⟩
      ⟨θnonnegative.trans phase, rootPhase.trans (by linarith only [Real.pi_pos])⟩ phase
  have lower := initialBarrier_re_ge_of_cos_ge (T.reg late) T.hC T.hP T.hw T.hwt
    (T.hε j).1 (T.hε j).2 T.hεmin sign j T.hK2 height cosine
  have product := mul_le_mul_of_nonneg_left cosine (Real.exp_pos (P.referenceLog j u)).le
  linarith only [lower, product, residual, budget]

#print axioms initialSetup_barrier_secant_above_level_one
#print axioms initialSetup_level_one_le_of_small_barrier

end Hilbert16.FramePolynomial.ChartRoomAssembly

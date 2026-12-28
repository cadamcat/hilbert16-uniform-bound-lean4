import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.WeightedCurves.SweepColumn
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SweepColumnDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Retest.PrefixSupport
/-! # The slope of the pole sweeps of a weighted chart along real columns

Along a real column controlled on an open window (`SweepColumnControlled`), each positive-multiple sweep of the
retained ratio of a weighted chart is differentiable at the points of the window where a chart comparison threshold is
ready, and its derivative is at most a chart constant times the scale and the rate of the owner band. This is
`MixedWeightedChart.pole_slope` read on the real ray only: the derivative of the ordinary point is that of the column.
Source: `02-flags.tex:866–868,900–916`; `08-mixed.tex:611–644`; `04-calculus.tex:101–127`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

-- from PoleSlopeAux

theorem columnSlope_rate_le_of_le (T : SweepColumn F n) (sign : Bool)
    {u : ℝ} (hu : T.geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    T.path.rate l u ≤ T.path.rate j u := by
  have hst : (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact hu
  rcases hjl.lt_or_eq with hlt | heq
  · exact (T.geometry.real_rate_order sign j j l u hst hlt).le
  · subst heq
    exact le_rfl

theorem columnSlope_exp_le_rate (T : SweepColumn F n) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    Real.exp u ≤ T.path.rate j u := by
  have hpu : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hsm : T.path.rate T.path.smallestNode u = Real.exp u := by
    unfold FreePath.rate
    have h : Filter.EventuallyEq (nhds u) (T.path.referenceLog T.path.smallestNode) Real.exp :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpu) (fun v hv => T.path.smallest_log v hv)
    rw [h.deriv_eq, Real.deriv_exp]
  have hjs : j ≤ T.path.smallestNode := by
    rw [Fin.le_def]
    have := T.path.smallest_last
    omega
  have hst : (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact hu
  rcases hjs.lt_or_eq with hlt | heq
  · rw [← hsm]
    exact (T.geometry.real_rate_order sign j j T.path.smallestNode u hst hlt).le
  · rw [heq, hsm]

theorem columnSlope_one_le_rate (T : SweepColumn F n) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.geometry.commonStart < u)
    (hlog : 1 ≤ T.path.referenceLog T.path.smallestNode u) :
    1 ≤ T.path.rate j u := by
  have hpu : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hexp : Real.exp u = T.path.referenceLog T.path.smallestNode u :=
    (T.path.smallest_log u hpu).symm
  have h1 : 1 ≤ Real.exp u := by
    rw [hexp]
    exact hlog
  exact h1.trans (columnSlope_exp_le_rate T sign j hu)

private theorem columnSlope_flagScaleVector_eq (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let T := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (T^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_pos hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_neg hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (T^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                exact hzero (F.triangular i j (le_of_not_gt hnot))
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

theorem columnSlope_flagScales_real (T : SweepColumn F n)
    (E : FlagChartExtension D) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, E.background (T.value v) l = (T.path.referenceBackground v l : ℂ)) :
    flagScales E (T.input v) = fun l => (Real.exp (T.path.referenceLog l v) : ℂ) := by
  classical
  have hord : complexOrdinaryPart (T.input v) = T.value v := by
    funext j
    simp [complexOrdinaryPart, SweepColumn.input, SweepColumn.value]
  have hfree : complexFreePart (T.input v) = fun l => Complex.exp (T.path.freeLog v l) := by
    funext l
    simp [complexFreePart, SweepColumn.input, SweepColumn.value]
  have hfreeLog : ∀ l, T.path.freeLog v l = ((T.path.freeLog v l).re : ℂ) := fun l =>
    Complex.ext (by simp) (by simp [T.path.freeLog_real v hstart l])
  unfold flagScales
  rw [hord, hfree]
  apply columnSlope_flagScaleVector_eq F _ _ _
  · intro l
    show (Real.exp (T.path.referenceLog (F.freeNode l) v) : ℂ) = Complex.exp (T.path.freeLog v l)
    rw [T.path.free_agreement l v hstart]
    conv_rhs => rw [hfreeLog l]
    rw [Complex.ofReal_exp]
  · intro i hi
    have hdep := T.path.dependent_agreement i v hstart hi
    show (Real.exp (T.path.referenceLog i v) : ℂ) = Complex.exp (∑ j, (F.coefficient i j : ℂ) *
      (Real.exp (T.path.referenceLog j v) : ℂ) + E.background (T.value v) i)
    rw [hbg i, hdep, Complex.ofReal_exp]
    push_cast
    rfl

private theorem columnSlope_exp_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := Fin.ext (by dsimp [j']; omega)
      refine Or.inr ⟨by simp [hzero 0 hjpos], ?_⟩
      rw [exponentOfCoordinates_zero m]
      exact ih (v := Fin.tail v) (j := j') (by simpa only [Fin.tail, hj'] using hj)
        (fun l hl => hzero l.succ (by rw [← hj']; exact Fin.succ_lt_succ_iff.mpr hl))

theorem columnSlope_firstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have heq : flagFirstIndex ν = Nat.find hex := by simp [flagFirstIndex, dif_pos hex]
  rw [heq] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

theorem columnSlope_firstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ν = 0 := funext fun l => h l.val l.isLt
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have heq : flagFirstIndex ν = Nat.find hex := by simp [flagFirstIndex, dif_pos hex]
  rw [heq]
  exact (Nat.find_spec hex).1

theorem columnSlope_firstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ν = 0 := funext fun l => h l.val l.isLt
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have heq : flagFirstIndex ν = Nat.find hex := by simp [flagFirstIndex, dif_pos hex]
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ :=
    Fin.ext heq
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
    intro hz
    exact (Nat.find_spec hex).2 (by rwa [hidx] at hz)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq0 | hgt
  · exact absurd (columnSlope_exp_neg_of_leading hneg (fun l hl =>
      columnSlope_firstIndex_zero_of_lt l.isLt hl)) (not_lt.mpr hpos.le)
  · exact absurd heq0 hnor
  · exact hgt

theorem columnSlope_analytic_ball_bounds {U : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {R : ℝ} (_hR : 0 < R)
    (hsub : Metric.closedBall (complexify b) (2 * R) ⊆ U) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (∀ w ∈ Metric.closedBall (complexify b) (2 * R), ‖f w‖ ≤ K) ∧
      ∀ w ∈ Metric.closedBall (complexify b) (2 * R),
        ∀ w' ∈ Metric.closedBall (complexify b) (2 * R), ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall (complexify b) (2 * R)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hcont : ContinuousOn f s := hf.continuousOn.mono hsub
  obtain ⟨K₀, hK₀⟩ := hs.exists_bound_of_continuousOn hcont
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨L₀, t, ht, hL⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    exact ⟨L₀, s ∩ t, inter_mem_nhdsWithin _ ht, hL.mono Set.inter_subset_right⟩
  obtain ⟨L₀, hL₀⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨max 0 K₀, (L₀ : ℝ) + 1, le_max_left _ _, by positivity, fun w hw => ?_, fun w hw w' hw' => ?_⟩
  · exact (hK₀ w hw).trans (le_max_right _ _)
  · have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hL₀) w hw w' hw'
    have hnorm : ‖f w - f w'‖ ≤ (L₀ : ℝ) * ‖w - w'‖ := by simpa only [dist_eq_norm] using hdist
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem columnSlope_ordinary_curve_deriv (T : SweepColumn F n) {u : ℝ}
    {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {O : Set ℝ} (hT : SweepColumnControlled E box M pw εm O T) (huO : u ∈ O)
    {U : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {R K L : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hsub : Metric.closedBall (complexify b) (2 * R) ⊆ U)
    (hKb : ∀ w ∈ Metric.closedBall (complexify b) (2 * R), ‖f w‖ ≤ K)
    (hLb : ∀ w ∈ Metric.closedBall (complexify b) (2 * R),
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * R), ‖f w - f w'‖ ≤ L * ‖w - w'‖)
    (hpu : T.value u ∈ Metric.ball (complexify b) R) :
    ∃ D : ℂ, HasDerivAt (fun v : ℝ => f (T.value v)) D u ∧
      ‖f (T.value u)‖ ≤ K ∧ ‖D‖ ≤ (|M| + 1) * L := by
  have hp : HasDerivAt (fun v : ℝ => T.value v) (deriv (fun v : ℝ => T.value v) u) u :=
    (differentiableAt_pi.mpr fun i => (hT.coord_diff huO i).1).hasDerivAt
  have hp_norm : ‖deriv (fun v : ℝ => T.value v) u‖ ≤ |M| := (hT.speed_le huO).1
  have hballsub : Metric.ball (complexify b) R ⊆ Metric.closedBall (complexify b) (2 * R) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hfAt : DifferentiableAt ℂ f (T.value u) :=
    (hf _ (hsub (hballsub hpu))).differentiableAt
  let Dval : ℂ := ((fderiv ℂ f (T.value u)).restrictScalars ℝ)
    (deriv (fun v : ℝ => T.value v) u)
  have hcomp : HasDerivAt (fun v : ℝ => f (T.value v)) Dval u :=
    (hfAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hp
  refine ⟨Dval, hcomp, hKb _ (hballsub hpu), ?_⟩
  have hlip : ∀ᶠ v : ℝ in nhds u,
      ‖f (T.value v) - f (T.value u)‖ ≤
        L * ‖T.value v - T.value u‖ := by
    filter_upwards [hp.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hpu)] with v hv
    exact hLb _ (hballsub hv) _ (hballsub hpu)
  have hbound : ‖Dval‖ ≤ L * (‖deriv (fun v : ℝ => T.value v) u‖ + 1) := by
    apply hcomp.le_of_lip' (by positivity)
    filter_upwards [hlip, (hasDerivAt_iff_isLittleO.mp hp).def one_pos] with v hv1 hv2
    have hpv : ‖T.value v - T.value u‖ ≤
        (‖deriv (fun v : ℝ => T.value v) u‖ + 1) * ‖v - u‖ := by
      have hsm : ‖(v - u) • deriv (fun v : ℝ => T.value v) u‖ =
          ‖v - u‖ * ‖deriv (fun v : ℝ => T.value v) u‖ := norm_smul _ _
      have h1 := norm_add_le
        (T.value v - T.value u - (v - u) • deriv (fun v : ℝ => T.value v) u)
        ((v - u) • deriv (fun v : ℝ => T.value v) u)
      rw [sub_add_cancel] at h1
      have h2 : ‖T.value v - T.value u -
          (v - u) • deriv (fun v : ℝ => T.value v) u‖ ≤ 1 * ‖v - u‖ := by simpa using hv2
      nlinarith [norm_nonneg (v - u), norm_nonneg (deriv (fun v : ℝ => T.value v) u)]
    calc ‖f (T.value v) - f (T.value u)‖
        ≤ L * ‖T.value v - T.value u‖ := hv1
      _ ≤ L * ((‖deriv (fun v : ℝ => T.value v) u‖ + 1) * ‖v - u‖) := mul_le_mul_of_nonneg_left hpv hL
      _ = L * (‖deriv (fun v : ℝ => T.value v) u‖ + 1) * ‖v - u‖ := by ring
  nlinarith


theorem columnSlope_sum_lower {N : ℕ} (ν L : Fin N → ℝ) (f : Fin N) (A c : ℝ)
    (hlow : ∀ l, l < f → ν l = 0) (hA : 0 ≤ A) (hbound : ∀ l, f < l → |ν l| ≤ A)
    (hgap : ∀ l, f < l → L l + c ≤ L f) (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2) :
    ν f / 2 * Real.exp (L f) ≤ ∑ l, ν l * Real.exp (L l) := by
  set X : ℝ := ν f * Real.exp (L f) with hX
  set Y : ℝ := A * Real.exp (L f) * Real.exp (-c) with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
  have hterm : ∀ l, (if l = f then X else 0) - Y ≤ ν l * Real.exp (L l) := by
    intro l
    rcases lt_trichotomy l f with hlt | heq | hgt
    · rw [if_neg (ne_of_lt hlt), hlow l hlt, zero_mul]
      linarith
    · rw [heq, if_pos rfl]
      linarith
    · rw [if_neg (ne_of_gt hgt)]
      have hexp : Real.exp (L l) ≤ Real.exp (L f) * Real.exp (-c) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hgap l hgt])
      have h1 : -|ν l| * Real.exp (L l) ≤ ν l * Real.exp (L l) :=
        mul_le_mul_of_nonneg_right (neg_abs_le (ν l)) (Real.exp_pos _).le
      have h2 : |ν l| * Real.exp (L l) ≤ A * Real.exp (L l) :=
        mul_le_mul_of_nonneg_right (hbound l hgt) (Real.exp_pos _).le
      have h3 : A * Real.exp (L l) ≤ Y := by
        rw [hY, mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp hA
      linarith
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hNY : (N : ℝ) * Y ≤ X / 2 := by
    have : (N : ℝ) * Y = ((N : ℝ) * A * Real.exp (-c)) * Real.exp (L f) := by rw [hY]; ring
    rw [this, hX]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (L f)).le]
  have hhalf : ν f / 2 * Real.exp (L f) = X / 2 := by rw [hX]; ring
  linarith

theorem columnSlope_shift_norm_le (T : SweepColumn F n)
    (E : FlagChartExtension D) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, E.background (T.value v) l = (T.path.referenceBackground v l : ℂ))
    (ν : Space m) (K : ℝ) (_hK : 0 ≤ K) (φ : ℂ) (hφ : ‖φ‖ ≤ K) (f : Fin m) (_hf : 0 < ν f)
    (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ) (hA : 0 ≤ A) (hbound : ∀ l, f < l → |ν l| ≤ A)
    (hgap : ∀ l, f < l → T.path.referenceLog l v + c ≤ T.path.referenceLog f v)
    (hsmall : (m : ℝ) * A * Real.exp (-c) ≤ ν f / 2) :
    ‖flagShiftFrom E 0 ν (T.input v) * φ‖ ≤
      K * Real.exp (-(ν f / 2 * Real.exp (T.path.referenceLog f v))) := by
  have hflag := columnSlope_flagScales_real T E hstart hbg
  have hS := columnSlope_sum_lower ν (fun l => T.path.referenceLog l v) f A c hlow hA hbound hgap hsmall
  have hre : (-∑ l : Fin m, if 0 ≤ l.val then (ν l : ℂ) * flagScales E (T.input v) l else 0).re =
      -∑ l, ν l * Real.exp (T.path.referenceLog l v) := by
    simp only [hflag, Nat.zero_le, ite_true, Complex.neg_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hnorm : ‖flagShiftFrom E 0 ν (T.input v)‖ =
      Real.exp (-∑ l, ν l * Real.exp (T.path.referenceLog l v)) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hre]
  rw [norm_mul, hnorm, mul_comm K]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hφ (norm_nonneg _) (Real.exp_pos _).le

theorem columnSlope_hasDerivAt_shift_mul {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ)
    (Λ : Fin N → ℝ) (u : ℝ) (hL : ∀ l, HasDerivAt (L l) (Λ l) u)
    (φ : ℝ → ℂ) (φ' : ℂ) (hφ : HasDerivAt φ φ' u) :
    HasDerivAt (fun v => Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ)) * φ v)
      (Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ)))) u := by
  have hE : ∀ l, HasDerivAt (fun v => (ν l : ℂ) * (Real.exp (L l v) : ℂ))
      ((ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) u := by
    intro l
    convert ((hL l).exp.ofReal_comp).const_mul (ν l : ℂ) using 1
    push_cast
    ring
  have hS : HasDerivAt (fun v => -∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ))
      (-∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) u := by
    convert (HasDerivAt.sum (fun l (_ : l ∈ Finset.univ) => hE l)).neg using 1
    funext v
    simp [Finset.sum_apply]
  convert hS.cexp.mul hφ using 1
  ring

theorem columnSlope_shift_deriv_bound {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ) (Λ : Fin N → ℝ)
    (u : ℝ) (f j : Fin N) (hf : 0 < ν f) (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ)
    (hA : ∀ l, |ν l| ≤ A) (hgap : ∀ l, f < l → L l u + c ≤ L f u)
    (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2)
    (hΛpos : ∀ l, 0 ≤ Λ l) (hΛle : ∀ l, f ≤ l → Λ l ≤ Λ j) (hΛj : 1 ≤ Λ j)
    (hLpos : ∀ l, 0 < Real.exp (L l u))
    (φ : ℝ → ℂ) (φ' : ℂ) (Kφ Cφ : ℝ) (hKφ : ‖φ u‖ ≤ Kφ) (hCφ : ‖φ'‖ ≤ Cφ) :
    ‖Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ)))‖ ≤
      (Cφ + Kφ * (N * A * (2 / ν f))) * Λ j := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA f)
  have hZf : 0 < Real.exp (L f u) := hLpos f
  have hΛj0 : 0 ≤ Λ j := by linarith
  have hKφ0 : 0 ≤ Kφ := (norm_nonneg _).trans hKφ
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans hCφ
  have hsum := columnSlope_sum_lower ν (fun l => L l u) f A c hlow hA0 (fun l _ => hA l)
    (fun l hl => hgap l hl) hsmall
  set Zf := Real.exp (L f u) with hZf_def
  set Sr := ∑ l, ν l * Real.exp (L l u) with hSr
  have hSc : (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) = ((-Sr : ℝ) : ℂ) := by
    rw [hSr]; push_cast; rfl
  have hEdec : Real.exp (-Sr) ≤ Real.exp (-(ν f / 2 * Zf)) := Real.exp_le_exp.mpr (by linarith)
  have hSp : ‖∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤ N * A * Zf * Λ j := by
    refine (norm_sum_le _ _).trans ?_
    have hRHS0 : 0 ≤ A * Zf * Λ j := mul_nonneg (mul_nonneg hA0 hZf.le) hΛj0
    have hterm : ∀ l : Fin N, ‖(ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤ A * Zf * Λ j := by
      intro l
      by_cases hν : ν l = 0
      · rw [hν]; simpa using hRHS0
      · have hfl : f ≤ l := by
          by_contra hlt; push_neg at hlt; exact hν (hlow l hlt)
        have hZl : Real.exp (L l u) ≤ Zf := by
          rcases eq_or_lt_of_le hfl with rfl | hlt'
          · exact le_rfl
          · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
              have := f.isLt
              exact_mod_cast (by omega : 1 ≤ N)
            have hNA : ν f ≤ (N : ℝ) * A :=
              (le_abs_self _).trans ((hA f).trans (le_mul_of_one_le_left hA0 hN1))
            have hc0 : 0 ≤ c := by
              by_contra hc
              push Not at hc
              have hexp1 : 1 < Real.exp (-c) := Real.one_lt_exp_iff.mpr (by linarith)
              have h1 : (N : ℝ) * A < (N : ℝ) * A * Real.exp (-c) :=
                lt_mul_of_one_lt_right (lt_of_lt_of_le hf hNA) hexp1
              linarith
            exact Real.exp_le_exp.mpr (by linarith [hgap l hlt'])
        have h3 : Real.exp (L l u) * Λ l ≤ Zf * Λ j := mul_le_mul hZl (hΛle l hfl) (hΛpos l) hZf.le
        have hpos1 : 0 ≤ Real.exp (L l u) * Λ l := mul_nonneg (hLpos l).le (hΛpos l)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hLpos l),
          abs_of_nonneg (hΛpos l)]
        calc |ν l| * (Real.exp (L l u) * Λ l) ≤ A * (Real.exp (L l u) * Λ l) :=
              mul_le_mul_of_nonneg_right (hA l) hpos1
          _ ≤ A * (Zf * Λ j) := mul_le_mul_of_nonneg_left h3 hA0
          _ = A * Zf * Λ j := by ring
    calc ∑ l : Fin N, ‖(ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖
        ≤ ∑ _l : Fin N, A * Zf * Λ j := Finset.sum_le_sum fun l _ => hterm l
      _ = N * A * Zf * Λ j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hXle : ‖φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤
      Cφ + Kφ * (N * A * Zf * Λ j) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul hKφ hSp (norm_nonneg _) hKφ0]
  have hnorm : ‖Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ))‖ = Real.exp (-Sr) := by
    rw [hSc, Complex.norm_exp, Complex.ofReal_re]
  have hZE : Zf * Real.exp (-(ν f / 2 * Zf)) ≤ 2 / ν f := by
    set x := ν f / 2 * Zf with hxdef
    have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hxe : x * Real.exp (-x) ≤ 1 := by
      calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hZx : Zf = (2 / ν f) * x := by rw [hxdef]; field_simp
    rw [hZx]
    calc 2 / ν f * x * Real.exp (-x) = (2 / ν f) * (x * Real.exp (-x)) := by ring
      _ ≤ (2 / ν f) * 1 := mul_le_mul_of_nonneg_left hxe (by positivity)
      _ = 2 / ν f := by ring
  rw [norm_mul, hnorm]
  calc Real.exp (-Sr) * ‖φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖
      ≤ Real.exp (-Sr) * (Cφ + Kφ * (N * A * Zf * Λ j)) :=
        mul_le_mul_of_nonneg_left hXle (Real.exp_pos _).le
    _ ≤ Real.exp (-(ν f / 2 * Zf)) * (Cφ + Kφ * (N * A * Zf * Λ j)) :=
        mul_le_mul_of_nonneg_right hEdec (by positivity)
    _ = Cφ * Real.exp (-(ν f / 2 * Zf)) + Kφ * N * A * Λ j *
          (Zf * Real.exp (-(ν f / 2 * Zf))) := by ring
    _ ≤ Cφ * Λ j + Kφ * N * A * Λ j * (2 / ν f) := by
        have h1 : Cφ * Real.exp (-(ν f / 2 * Zf)) ≤ Cφ :=
          mul_le_of_le_one_right hCφ0 (Real.exp_le_one_iff.mpr (by nlinarith))
        have h1' : Cφ ≤ Cφ * Λ j := le_mul_of_one_le_right hCφ0 hΛj
        have hK : 0 ≤ Kφ * N * A * Λ j := by positivity
        linarith [mul_le_mul_of_nonneg_left hZE hK]
    _ = (Cφ + Kφ * (N * A * (2 / ν f))) * Λ j := by ring

theorem columnSlope_small_exp (K δ μ Z : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hμ : 0 < μ)
    (hZ : 2 * (K + 1) / (μ * δ) ≤ Z) : K * Real.exp (-(μ / 2 * Z)) ≤ δ := by
  have hμ2 : 0 < μ / 2 := by positivity
  have hxK : (K + 1) / δ ≤ μ / 2 * Z := by
    rw [show (K + 1) / δ = μ / 2 * (2 * (K + 1) / (μ * δ)) by field_simp]
    exact mul_le_mul_of_nonneg_left hZ hμ2.le
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hxpos : 0 < μ / 2 * Z := mul_pos hμ2 hZpos
  have hE : μ / 2 * Z * Real.exp (-(μ / 2 * Z)) ≤ 1 := by
    have hx' : μ / 2 * Z ≤ Real.exp (μ / 2 * Z) := by linarith [Real.add_one_le_exp (μ / 2 * Z)]
    calc μ / 2 * Z * Real.exp (-(μ / 2 * Z)) ≤ Real.exp (μ / 2 * Z) * Real.exp (-(μ / 2 * Z)) :=
          mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hδx : K + 1 ≤ δ * (μ / 2 * Z) := by
    have := (div_le_iff₀ hδ).mp hxK; linarith
  by_contra hcon
  push Not at hcon
  have h1 : δ * (μ / 2 * Z) < K * Real.exp (-(μ / 2 * Z)) * (μ / 2 * Z) :=
    mul_lt_mul_of_pos_right hcon hxpos
  have h2 : K * (μ / 2 * Z * Real.exp (-(μ / 2 * Z))) ≤ K := mul_le_of_le_one_right hK hE
  linarith [show K * Real.exp (-(μ / 2 * Z)) * (μ / 2 * Z) =
    K * (μ / 2 * Z * Real.exp (-(μ / 2 * Z))) by ring]

theorem columnSlope_one_add_sum_bounds {cnt : ℕ} (κ y : Fin cnt → ℂ) (Kκ δ : ℝ)
    (hκ : ∀ t, ‖κ t‖ ≤ Kκ) (hy : ∀ t, ‖y t‖ ≤ δ) (hKκ : 0 ≤ Kκ)
    (hprod : (cnt : ℝ) * Kκ * δ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + ∑ t, κ t * y t‖ ∧ ‖1 + ∑ t, κ t * y t‖ ≤ 3 / 2 := by
  have hs : ‖∑ t, κ t * y t‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t : Fin cnt, ‖κ t * y t‖
        ≤ ∑ _t : Fin cnt, Kκ * δ := Finset.sum_le_sum fun t _ => by
          rw [norm_mul]
          exact mul_le_mul (hκ t) (hy t) (norm_nonneg _) hKκ
      _ = (cnt : ℝ) * Kκ * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 / 2 := hprod
  have hup := norm_add_le (1 : ℂ) (∑ t, κ t * y t)
  have hlow := norm_sub_le (1 + ∑ t, κ t * y t) (∑ t, κ t * y t)
  rw [add_sub_cancel_right, norm_one] at hlow
  rw [norm_one] at hup
  constructor <;> linarith

theorem columnSlope_quot_norm_bound (U U' N N' D D' : ℂ) (Ub Up Nb Nd Db Dd : ℝ)
    (hUb : ‖U‖ ≤ Ub) (hUp : ‖U'‖ ≤ Up) (hNb : ‖N‖ ≤ Nb) (hNd : ‖N'‖ ≤ Nd) (hDl : 1 / 2 ≤ ‖D‖)
    (hDu : ‖D‖ ≤ Db) (hDd : ‖D'‖ ≤ Dd) (hNb0 : 0 ≤ Nb) (hUb0 : 0 ≤ Ub) (hUp0 : 0 ≤ Up)
    (hNd0 : 0 ≤ Nd) (_hDd0 : 0 ≤ Dd) (_hDb0 : 0 ≤ Db) :
    ‖U * N / D‖ ≤ 2 * Ub * Nb ∧
      ‖((U' * N + U * N') * D - U * N * D') / D ^ 2‖ ≤
        4 * ((Up * Nb + Ub * Nd) * Db + Ub * Nb * Dd) := by
  have hD0 : 0 < ‖D‖ := by linarith
  constructor
  · rw [norm_div, norm_mul, div_le_iff₀ hD0]
    have h1 : ‖U‖ * ‖N‖ ≤ Ub * Nb := mul_le_mul hUb hNb (norm_nonneg _) hUb0
    nlinarith [mul_nonneg hUb0 hNb0]
  · rw [norm_div, norm_pow]
    have hX : ‖(U' * N + U * N') * D - U * N * D'‖ ≤
        (Up * Nb + Ub * Nd) * Db + Ub * Nb * Dd := by
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖(U' * N + U * N') * D‖ ≤ (Up * Nb + Ub * Nd) * Db := by
        rw [norm_mul]
        refine mul_le_mul ?_ hDu (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hUp hNb (norm_nonneg _) hUp0)
          (mul_le_mul hUb hNd (norm_nonneg _) hUb0)
      have hb : ‖U * N * D'‖ ≤ Ub * Nb * Dd := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hUb hNb (norm_nonneg _) hUb0) hDd (norm_nonneg _) (by positivity)
      linarith
    have hD2 : (1 / 4 : ℝ) ≤ ‖D‖ ^ 2 := by nlinarith
    have hpos : 0 < ‖D‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [hX, norm_nonneg ((U' * N + U * N') * D - U * N * D')]

theorem columnSlope_assemble_hasDerivAt (mult : ℝ) (Z U N D : ℝ → ℂ) (Z' U' N' D' : ℂ) (u : ℝ)
    (hZ : HasDerivAt Z Z' u) (hU : HasDerivAt U U' u) (hN : HasDerivAt N N' u)
    (hD : HasDerivAt D D' u) (hD0 : D u ≠ 0) :
    HasDerivAt (fun v => mult * (Z v * (U v * N v / D v)).re)
      (mult * (Z' * (U u * N u / D u) +
        Z u * (((U' * N u + U u * N') * D u - U u * N u * D') / D u ^ 2)).re) u := by
  have hq : HasDerivAt (fun v => U v * N v / D v)
      (((U' * N u + U u * N') * D u - U u * N u * D') / D u ^ 2) u :=
    (hU.mul hN).div hD hD0
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hZ.mul hq)
  exact h.const_mul mult

theorem columnSlope_final_bound (mult Zk Zj Λk Λj Ub WD : ℝ) (Z' Zc Wv Wd : ℂ) (hmult : 0 ≤ mult)
    (hZ' : ‖Z'‖ = Zk * Λk) (hZc : ‖Zc‖ = Zk) (hWv : ‖Wv‖ ≤ 3 * Ub) (hWd : ‖Wd‖ ≤ WD * Λj)
    (hZkZj : Zk ≤ Zj) (hΛkΛj : Λk ≤ Λj) (hZk0 : 0 ≤ Zk) (hΛk0 : 0 ≤ Λk) (hΛj0 : 0 ≤ Λj)
    (hUb0 : 0 ≤ Ub) (hWD0 : 0 ≤ WD) :
    |mult * (Z' * Wv + Zc * Wd).re| ≤ mult * (3 * Ub + WD) * Zj * Λj := by
  have hZj0 : 0 ≤ Zj := le_trans hZk0 hZkZj
  have h1 := norm_add_le (Z' * Wv) (Zc * Wd)
  rw [norm_mul, norm_mul] at h1
  have h2 : ‖Z'‖ * ‖Wv‖ ≤ (Zk * Λk) * (3 * Ub) := by
    rw [hZ']; exact mul_le_mul_of_nonneg_left hWv (mul_nonneg hZk0 hΛk0)
  have h3 : ‖Zc‖ * ‖Wd‖ ≤ Zk * (WD * Λj) := by
    rw [hZc]; exact mul_le_mul_of_nonneg_left hWd hZk0
  have a1 : Zk * Λk ≤ Zj * Λj := mul_le_mul hZkZj hΛkΛj hΛk0 hZj0
  have h4 : Zk * Λk * (3 * Ub) + Zk * (WD * Λj) ≤ Zj * Λj * (3 * Ub) + Zj * (WD * Λj) := by
    linarith [mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ 3 * Ub),
      mul_le_mul_of_nonneg_right hZkZj (mul_nonneg hWD0 hΛj0)]
  calc |mult * (Z' * Wv + Zc * Wd).re| = mult * |(Z' * Wv + Zc * Wd).re| := by
        rw [abs_mul, abs_of_nonneg hmult]
    _ ≤ mult * ‖Z' * Wv + Zc * Wd‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hmult
    _ ≤ mult * (Zk * Λk * (3 * Ub) + Zk * (WD * Λj)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hmult
    _ ≤ mult * (Zj * Λj * (3 * Ub) + Zj * (WD * Λj)) := mul_le_mul_of_nonneg_left h4 hmult
    _ = mult * (3 * Ub + WD) * Zj * Λj := by ring


theorem columnSlope_value_real (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (hjb : j ≤ X.binNode) (T : SweepColumn F n)
    {v : ℝ} (hstart : T.path.start < v)
    (hordDom : T.value v ∈ X.baseData.ordinaryDomain)
    (hbg : ∀ l, X.baseExtension.background (T.value v) l =
      (T.path.referenceBackground v l : ℂ))
    (hden : 1 + ∑ t, (X.poleRatio ν hν).denominator t (T.value v) *
        ((X.basePres ν hν).pointAt j.val (T.input v)).1 t ≠ 0) :
    (X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T.input v)) =
      (Real.exp (T.path.referenceLog X.binNode v) : ℂ) *
        ((X.poleRatio ν hν).unit (T.value v) *
          (1 + ∑ t, (X.poleRatio ν hν).numerator t (T.value v) *
            ((X.basePres ν hν).pointAt j.val (T.input v)).1 t) /
          (1 + ∑ t, (X.poleRatio ν hν).denominator t (T.value v) *
            ((X.basePres ν hν).pointAt j.val (T.input v)).1 t)) := by
  let P := X.basePres ν hν
  let Q := X.poleRatio ν hν
  let x : ComplexSpace (n + k) := T.input v
  have hord : complexOrdinaryPart x = T.value v := by
    funext q; simp [x, complexOrdinaryPart, SweepColumn.input, SweepColumn.value]
  have hF1 := columnSlope_flagScales_real T X.baseExtension hstart hbg
  have hZ : flagScales X.baseExtension x X.binNode =
      (Real.exp (T.path.referenceLog X.binNode v) : ℂ) := congrFun hF1 X.binNode
  have hnotEarly : ¬ P.Early j.val Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge (le_trans (Fin.le_def.mp hjb) (X.pole_inverse_late ν hν).le)
  have hslot : (P.pointAt j.val x).1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [FlagPresentation.pointAt, hnotEarly]
  have hfreeNe : ∀ s : Fin k, complexFreePart x s ≠ 0 := by
    intro s
    simp [x, complexFreePart, SweepColumn.input, SweepColumn.value, Complex.exp_ne_zero]
  have harg := X.pole_inverse_value ν hν x (by rwa [hord]) hfreeNe
  have hZne : (Real.exp (T.path.referenceLog X.binNode v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hpt2 : (P.pointAt j.val x).2 = T.value v := hord
  unfold RationalPoleRatio.value
  change Q.unit (P.pointAt j.val x).2 *
      (1 + ∑ t, Q.numerator t (P.pointAt j.val x).2 * (P.pointAt j.val x).1 t) /
      ((P.pointAt j.val x).1 Q.inverseSlot *
        (1 + ∑ t, Q.denominator t (P.pointAt j.val x).2 * (P.pointAt j.val x).1 t)) = _
  rw [hslot, harg, hZ, hpt2]
  dsimp only [P, Q, x] at *
  field_simp [hZne, hden]

private theorem columnSlope_corr_sum_deriv {cnt : ℕ} {j : Fin m}
    (T : SweepColumn F n) {u : ℝ}
    {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {O : Set ℝ} (hT : SweepColumnControlled E box M pw εm O T) (huO : u ∈ O)
    {U : Set (ComplexSpace n)} (κ : Fin cnt → ComplexSpace n → ℂ)
    (hκ_an : ∀ t, AnalyticOnNhd ℂ (κ t) U)
    {R : ℝ} (hR : 0 < R) (hclosed : Metric.closedBall (complexify b) (2 * R) ⊆ U)
    (hpu : T.value u ∈ Metric.ball (complexify b) R)
    (Kt Lt : Fin cnt → ℝ) (Ksum Lsum δ Cy : ℝ)
    (hKt0 : ∀ t, 0 ≤ Kt t) (hLt0 : ∀ t, 0 ≤ Lt t)
    (hKtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * R) → ‖κ t w‖ ≤ Kt t)
    (hLtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * R) →
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * R), ‖κ t w - κ t w'‖ ≤ Lt t * ‖w - w'‖)
    (hKsum : Ksum = ∑ t, Kt t) (hLsum : Lsum = ∑ t, Lt t)
    (hδ0 : 0 ≤ δ) (_hCy0 : 0 ≤ Cy) (hΛj1 : 1 ≤ T.path.rate j u)
    (y : Fin cnt → ℝ → ℂ)
    (hy : ∀ t, ‖y t u‖ ≤ δ ∧ ∃ dy : ℂ, HasDerivAt (y t) dy u ∧ ‖dy‖ ≤ Cy * T.path.rate j u) :
    (∀ t, ‖κ t (T.value u)‖ ≤ Ksum) ∧
      ∃ dS : ℂ, HasDerivAt (fun v : ℝ => 1 + ∑ t, κ t (T.value v) * y t v) dS u ∧
        ‖dS‖ ≤ (cnt : ℝ) * ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by
  have hKsum0 : 0 ≤ Ksum := by rw [hKsum]; exact Finset.sum_nonneg fun t _ => hKt0 t
  have hLsum0 : 0 ≤ Lsum := by rw [hLsum]; exact Finset.sum_nonneg fun t _ => hLt0 t
  have hΛj0 : 0 ≤ T.path.rate j u := by linarith
  have hκ_le : ∀ t, Kt t ≤ Ksum := fun t => by
    rw [hKsum]; exact Finset.single_le_sum (f := Kt) (fun _ _ => hKt0 _) (Finset.mem_univ t)
  have hL_le : ∀ t, Lt t ≤ Lsum := fun t => by
    rw [hLsum]; exact Finset.single_le_sum (f := Lt) (fun _ _ => hLt0 _) (Finset.mem_univ t)
  have hterm : ∀ t : Fin cnt, ‖κ t (T.value u)‖ ≤ Ksum ∧
      ∃ dt : ℂ, HasDerivAt (fun v : ℝ => κ t (T.value v) * y t v) dt u ∧
        ‖dt‖ ≤ ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by
    intro t
    obtain ⟨Dκ, hdκ, hκb, hDκb⟩ := columnSlope_ordinary_curve_deriv T hT huO
      (hκ_an t) hR (hKt0 t) (hLt0 t) hclosed (hKtb t) (hLtb t) hpu
    obtain ⟨hyt, dy, hdy, hdyb⟩ := hy t
    refine ⟨hκb.trans (hκ_le t), _, hdκ.mul hdy, ?_⟩
    have h1 : ‖Dκ * y t u‖ ≤ (|M| + 1) * Lsum * δ := by
      rw [norm_mul]
      exact mul_le_mul (hDκb.trans (mul_le_mul_of_nonneg_left (hL_le t) (by positivity))) hyt (norm_nonneg _) (by positivity)
    have h2 : ‖κ t (T.value u) * dy‖ ≤ Ksum * (Cy * T.path.rate j u) := by
      rw [norm_mul]
      exact mul_le_mul (hκb.trans (hκ_le t)) hdyb (norm_nonneg _) hKsum0
    have h1' : (|M| + 1) * Lsum * δ ≤ (|M| + 1) * Lsum * δ * T.path.rate j u :=
      le_mul_of_one_le_right (by positivity) hΛj1
    calc ‖Dκ * y t u + κ t (T.value u) * dy‖
        ≤ ‖Dκ * y t u‖ + ‖κ t (T.value u) * dy‖ := norm_add_le _ _
      _ ≤ (|M| + 1) * Lsum * δ + Ksum * (Cy * T.path.rate j u) := add_le_add h1 h2
      _ ≤ ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by linarith
  choose hκ_ub dt hdt hdtb using hterm
  refine ⟨hκ_ub, ∑ t, dt t, ?_, ?_⟩
  · have hs : HasDerivAt (fun v : ℝ => ∑ t, κ t (T.value v) * y t v) (∑ t, dt t) u := by
      convert HasDerivAt.sum (fun t (_ : t ∈ Finset.univ) => hdt t) using 1
      funext v; simp [Finset.sum_apply]
    exact hs.const_add 1
  · calc ‖∑ t, dt t‖ ≤ ∑ t, ‖dt t‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin cnt, ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u :=
        Finset.sum_le_sum fun t _ => hdtb t
      _ = (cnt : ℝ) * ((|M| + 1) * Lsum * δ + Ksum * Cy) * T.path.rate j u := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem columnSlope_finish (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (hjb : j ≤ X.binNode) (T : SweepColumn F n)
    (i : Fin (X.poleLattices ν hν j.val).count) (u : ℝ) (hu0 : T.geometry.commonStart < u)
    (hpu : T.value u ∈ Metric.ball (complexify b) X.radius)
    (hclosed : Metric.closedBall (complexify b) (2 * X.radius) ⊆ X.baseData.ordinaryDomain)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧
      T.value v ∈ X.baseData.ordinaryDomain ∧
      ∀ l, X.baseExtension.background (T.value v) l =
        (T.path.referenceBackground v l : ℂ))
    (Ku Lu Knum Lnum Kden Lden δ Cy : ℝ)
    (hKu0 : 0 ≤ Ku) (hLu0 : 0 ≤ Lu) (hKnum0 : 0 ≤ Knum) (hLnum0 : 0 ≤ Lnum)
    (hKden0 : 0 ≤ Kden) (hLden0 : 0 ≤ Lden) (hδ0 : 0 < δ) (hCy0 : 0 ≤ Cy)
    (hδ : δ = 1 / (2 * (((X.basePres ν hν).count : ℝ) * (Knum + Kden) + 1)))
    (Knt Lnt : Fin (X.basePres ν hν).count → ℝ)
    (hKnt0 : ∀ t, 0 ≤ Knt t) (hLnt0 : ∀ t, 0 ≤ Lnt t)
    (hKntb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ‖(X.poleRatio ν hν).numerator t w‖ ≤ Knt t)
    (hLntb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * X.radius),
        ‖(X.poleRatio ν hν).numerator t w - (X.poleRatio ν hν).numerator t w'‖ ≤ Lnt t * ‖w - w'‖)
    (Kdt Ldt : Fin (X.basePres ν hν).count → ℝ)
    (hKdt0 : ∀ t, 0 ≤ Kdt t) (hLdt0 : ∀ t, 0 ≤ Ldt t)
    (hKdtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ‖(X.poleRatio ν hν).denominator t w‖ ≤ Kdt t)
    (hLdtb : ∀ t w, w ∈ Metric.closedBall (complexify b) (2 * X.radius) →
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * X.radius),
        ‖(X.poleRatio ν hν).denominator t w - (X.poleRatio ν hν).denominator t w'‖ ≤ Ldt t * ‖w - w'‖)
    (hKnum : Knum = ∑ t, Knt t) (hLnum : Lnum = ∑ t, Lnt t)
    (hKden : Kden = ∑ t, Kdt t) (hLden : Lden = ∑ t, Ldt t)
    {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {O : Set ℝ} (hT : SweepColumnControlled E box M pw εm O T) (huO : u ∈ O)
    {c'' : ℝ} (hc''0 : 0 ≤ c'')
    (hgapR : ∀ x y : Fin m, x < y → T.path.referenceLog y u + c'' ≤ T.path.referenceLog x u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u) (hΛj1 : 1 ≤ T.path.rate j u)
    (Du : ℂ)
    (hdU : HasDerivAt (fun v : ℝ => (X.poleRatio ν hν).unit (T.value v)) Du u)
    (hUb : ‖(X.poleRatio ν hν).unit (T.value u)‖ ≤ Ku)
    (hDUb : ‖Du‖ ≤ (|M| + 1) * Lu)
    (hy_all : ∀ t : Fin (X.basePres ν hν).count,
      ‖((X.basePres ν hν).pointAt j.val (T.input u)).1 t‖ ≤ δ ∧
      ∃ dy : ℂ, HasDerivAt (fun v : ℝ => ((X.basePres ν hν).pointAt j.val (T.input v)).1 t) dy u ∧
        ‖dy‖ ≤ Cy * T.path.rate j u) :
    let P := X.basePres ν hν
    let Latt := X.poleLattices ν hν j.val
    let Cnd := (P.count : ℝ) * ((|M| + 1) * Lnum * δ + Knum * Cy)
    let Cdd := (P.count : ℝ) * ((|M| + 1) * Lden * δ + Kden * Cy)
    let WD := 4 * (((|M| + 1) * Lu * (3 / 2) + Ku * Cnd) * (3 / 2) + Ku * (3 / 2) * Cdd)
    let Cd := (∑ i' : Fin Latt.count, Latt.multiple i') * (3 * Ku + WD)
    DifferentiableAt ℝ (fun v : ℝ => Latt.multiple i *
      ((X.poleRatio ν hν).value (P.pointAt j.val (T.input v))).re) u ∧
    |deriv (fun v : ℝ => Latt.multiple i *
      ((X.poleRatio ν hν).value (P.pointAt j.val (T.input v))).re) u| ≤
      Cd * T.path.scale j u * T.path.rate j u := by
  dsimp only
  let P := X.basePres ν hν
  let Q := X.poleRatio ν hν
  let Latt := X.poleLattices ν hν j.val
  let y : Fin P.count → ℝ → ℂ := fun t v => (P.pointAt j.val (T.input v)).1 t
  obtain ⟨hnum_ub, dN, hdN, hdNb⟩ := columnSlope_corr_sum_deriv (j := j) T hT huO
    Q.numerator (X.pole_coefficients ν hν).2.1 X.radius_pos hclosed hpu
    Knt Lnt Knum Lnum δ Cy hKnt0 hLnt0 hKntb hLntb hKnum hLnum hδ0.le hCy0 hΛj1 y hy_all
  obtain ⟨hden_ub, dD, hdD, hdDb⟩ := columnSlope_corr_sum_deriv (j := j) T hT huO
    Q.denominator (X.pole_coefficients ν hν).2.2 X.radius_pos hclosed hpu
    Kdt Ldt Kden Lden δ Cy hKdt0 hLdt0 hKdtb hLdtb hKden hLden hδ0.le hCy0 hΛj1 y hy_all
  have hpos_den : 0 < 2 * ((P.count : ℝ) * (Knum + Kden) + 1) := by positivity
  have hprodN : (P.count : ℝ) * Knum * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ hpos_den]
    nlinarith [Nat.cast_nonneg (α := ℝ) P.count, hKden0]
  have hprodD : (P.count : ℝ) * Kden * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ hpos_den]
    nlinarith [Nat.cast_nonneg (α := ℝ) P.count, hKnum0]
  obtain ⟨_, hNhi⟩ := columnSlope_one_add_sum_bounds
    (fun t => Q.numerator t (T.value u)) (fun t => y t u) Knum δ
    hnum_ub (fun t => (hy_all t).1) hKnum0 hprodN
  obtain ⟨hDlo, hDhi⟩ := columnSlope_one_add_sum_bounds
    (fun t => Q.denominator t (T.value u)) (fun t => y t u) Kden δ
    hden_ub (fun t => (hy_all t).1) hKden0 hprodD
  have hD0 : 1 + ∑ t, Q.denominator t (T.value u) * y t u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hDlo; norm_num at hDlo
  have hZ : HasDerivAt (fun v : ℝ => (Real.exp (T.path.referenceLog X.binNode v) : ℂ))
      ((Real.exp (T.path.referenceLog X.binNode u) * T.path.rate X.binNode u : ℝ) : ℂ) u :=
    (((T.path.referenceLog_smooth X.binNode).differentiable (by simp)).differentiableAt.hasDerivAt.exp).ofReal_comp
  have heq : (fun v : ℝ => Latt.multiple i * (Q.value (P.pointAt j.val (T.input v))).re) =ᶠ[nhds u]
      fun v => Latt.multiple i * ((Real.exp (T.path.referenceLog X.binNode v) : ℂ) *
        (Q.unit (T.value v) *
          (1 + ∑ t, Q.numerator t (T.value v) * y t v) /
          (1 + ∑ t, Q.denominator t (T.value v) * y t v))).re := by
    filter_upwards [hcolE, hdD.continuousAt.eventually_ne hD0] with v hv hDv
    rw [columnSlope_value_real X ν hν j hjb T hv.1 hv.2.1 hv.2.2 hDv]
  have hX := (columnSlope_assemble_hasDerivAt (Latt.multiple i)
    (fun v => (Real.exp (T.path.referenceLog X.binNode v) : ℂ))
    (fun v => Q.unit (T.value v))
    (fun v => 1 + ∑ t, Q.numerator t (T.value v) * y t v)
    (fun v => 1 + ∑ t, Q.denominator t (T.value v) * y t v)
    _ Du dN dD u hZ hdU hdN hdD hD0).congr_of_eventuallyEq heq
  refine ⟨hX.differentiableAt, ?_⟩
  rw [hX.deriv]
  let Cnd := (P.count : ℝ) * ((|M| + 1) * Lnum * δ + Knum * Cy)
  let Cdd := (P.count : ℝ) * ((|M| + 1) * Lden * δ + Kden * Cy)
  let WD := 4 * (((|M| + 1) * Lu * (3 / 2) + Ku * Cnd) * (3 / 2) + Ku * (3 / 2) * Cdd)
  have hΛj0 : 0 ≤ T.path.rate j u := hΛpos j
  have hDUb' : ‖Du‖ ≤ (|M| + 1) * Lu * T.path.rate j u :=
    hDUb.trans (le_mul_of_one_le_right (by positivity) hΛj1)
  obtain ⟨hWb, hW'b⟩ := columnSlope_quot_norm_bound
    (Q.unit (T.value u)) Du _ dN _ dD
    Ku ((|M| + 1) * Lu * T.path.rate j u) (3 / 2) (Cnd * T.path.rate j u) (3 / 2) (Cdd * T.path.rate j u)
    hUb hDUb' hNhi hdNb hDlo hDhi hdDb
    (by norm_num) hKu0 (by positivity) (by positivity) (by positivity) (by norm_num)
  have hWD_eq : 4 * ((((|M| + 1) * Lu * T.path.rate j u) * (3 / 2) + Ku * (Cnd * T.path.rate j u)) * (3 / 2) +
      Ku * (3 / 2) * (Cdd * T.path.rate j u)) = WD * T.path.rate j u := by dsimp [WD]; ring
  rw [hWD_eq] at hW'b
  have hZkle : Real.exp (T.path.referenceLog X.binNode u) ≤ T.path.scale j u := by
    show Real.exp (T.path.referenceLog X.binNode u) ≤ Real.exp (T.path.referenceLog j u)
    rcases eq_or_lt_of_le hjb with rfl | hlt
    · exact le_rfl
    · exact Real.exp_le_exp.mpr (by linarith [hgapR j X.binNode hlt])
  have hΛkle : T.path.rate X.binNode u ≤ T.path.rate j u := columnSlope_rate_le_of_le T true hu0 hjb
  have hZ'n : ‖((Real.exp (T.path.referenceLog X.binNode u) * T.path.rate X.binNode u : ℝ) : ℂ)‖ =
      Real.exp (T.path.referenceLog X.binNode u) * T.path.rate X.binNode u := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΛpos X.binNode))]
  have hZun : ‖(Real.exp (T.path.referenceLog X.binNode u) : ℂ)‖ =
      Real.exp (T.path.referenceLog X.binNode u) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hWb3 : ‖Q.unit (T.value u) * (1 + ∑ t, Q.numerator t (T.value u) * y t u) /
      (1 + ∑ t, Q.denominator t (T.value u) * y t u)‖ ≤ 3 * Ku := by linarith [hWb]
  have hfin := columnSlope_final_bound (Latt.multiple i)
    (Real.exp (T.path.referenceLog X.binNode u)) (T.path.scale j u)
    (T.path.rate X.binNode u) (T.path.rate j u) Ku WD _ _ _ _
    (Latt.multiple_positive i).le hZ'n hZun hWb3 hW'b hZkle hΛkle
    (Real.exp_pos _).le (hΛpos X.binNode) hΛj0 hKu0 (by dsimp [WD, Cnd, Cdd]; positivity)
  have hmle : Latt.multiple i ≤ ∑ i' : Fin Latt.count, Latt.multiple i' :=
    Finset.single_le_sum (f := fun i' => Latt.multiple i')
      (fun i' _ => (Latt.multiple_positive i').le) (Finset.mem_univ i)
  refine hfin.trans ?_
  apply mul_le_mul_of_nonneg_right _ hΛj0
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right hmle (by dsimp [WD, Cnd, Cdd]; positivity)


/-- Along the real column after the common start, each positive-multiple sweep of the retained
ratio is differentiable and its derivative is at most a chart-determined constant times the owner
band's scale and rate, beyond a chart comparison threshold.
Source: `02-flags.tex:866–868,900–916`; `08-mixed.tex:611–644`. -/
theorem MixedWeightedChart.column_slope (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (_hjl : X.lead < j) (hjb : j ≤ X.binNode)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ (Cd : ℝ) (H : RateThreshold m), 0 ≤ Cd ∧ (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (O : Set ℝ) (T : SweepColumn F n),
        SweepColumnControlled X.extension X.boxRoom M pw εm O T →
        ∀ (i : Fin (X.poleLattices ν hν j.val).count) (u : ℝ),
          u ∈ O → H.Ready T.path u →
          DifferentiableAt ℝ (fun v : ℝ => (X.poleLattices ν hν j.val).multiple i *
            ((X.poleRatio ν hν).value
              ((X.basePres ν hν).pointAt j.val (T.input v))).re) u ∧
          |deriv (fun v : ℝ => (X.poleLattices ν hν j.val).multiple i *
            ((X.poleRatio ν hν).value
              ((X.basePres ν hν).pointAt j.val (T.input v))).re) u| ≤
            Cd * T.path.scale j u * T.path.rate j u := by
  classical
  let P := X.basePres ν hν
  let Q := X.poleRatio ν hν
  let Latt := X.poleLattices ν hν j.val
  have hclosed : Metric.closedBall (complexify b) (2 * X.radius) ⊆ X.baseData.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  have hclosedP : Metric.closedBall (complexify b) (2 * X.radius) ⊆ P.ordinaryDomain := by
    rwa [X.basePres_ordinary ν hν]
  obtain ⟨Ku, Lu, hKu0, hLu0, hKub, hLub⟩ :=
    columnSlope_analytic_ball_bounds (X.pole_coefficients ν hν).1 X.radius_pos hclosed
  choose Knt Lnt hKnt0 hLnt0 hKntb hLntb using fun t : Fin P.count =>
    columnSlope_analytic_ball_bounds ((X.pole_coefficients ν hν).2.1 t) X.radius_pos hclosed
  choose Kdt Ldt hKdt0 hLdt0 hKdtb hLdtb using fun t : Fin P.count =>
    columnSlope_analytic_ball_bounds ((X.pole_coefficients ν hν).2.2 t) X.radius_pos hclosed
  choose Kft Lft hKft0 hLft0 hKftb hLftb using fun t : Fin P.count =>
    columnSlope_analytic_ball_bounds (P.factor_analytic t) X.radius_pos hclosedP
  let Knum : ℝ := ∑ t, Knt t
  let Lnum : ℝ := ∑ t, Lnt t
  let Kden : ℝ := ∑ t, Kdt t
  let Lden : ℝ := ∑ t, Ldt t
  let Kfac : ℝ := ∑ t, Kft t
  let Lfac : ℝ := ∑ t, Lft t
  have hKnum0 : 0 ≤ Knum := Finset.sum_nonneg fun t _ => hKnt0 t
  have hLnum0 : 0 ≤ Lnum := Finset.sum_nonneg fun t _ => hLnt0 t
  have hKden0 : 0 ≤ Kden := Finset.sum_nonneg fun t _ => hKdt0 t
  have hLden0 : 0 ≤ Lden := Finset.sum_nonneg fun t _ => hLdt0 t
  have hKfac0 : 0 ≤ Kfac := Finset.sum_nonneg fun t _ => hKft0 t
  have hLfac0 : 0 ≤ Lfac := Finset.sum_nonneg fun t _ => hLft0 t
  let fidx : Fin P.count → Fin m := fun t =>
    ⟨flagFirstIndex (P.exponent t), columnSlope_firstIndex_lt_of_pos (P.exponent_positive t)⟩
  have hg : ∀ t, 0 < P.exponent t (fidx t) := fun t =>
    columnSlope_firstIndex_pos (P.exponent_positive t)
  let μ : ℝ := 1 / (1 + ∑ t, 1 / P.exponent t (fidx t))
  have hμ0 : 0 < μ := by
    have : 0 ≤ ∑ t, 1 / P.exponent t (fidx t) :=
      Finset.sum_nonneg fun t _ => (one_div_pos.mpr (hg t)).le
    exact div_pos one_pos (by linarith)
  have hμle : ∀ t, μ ≤ P.exponent t (fidx t) := by
    intro t
    have hsum0 : 0 ≤ ∑ s, 1 / P.exponent s (fidx s) :=
      Finset.sum_nonneg fun s _ => (one_div_pos.mpr (hg s)).le
    dsimp [μ]
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / P.exponent t (fidx t) ≤ ∑ s, 1 / P.exponent s (fidx s) :=
      Finset.single_le_sum (f := fun s => 1 / P.exponent s (fidx s))
        (fun s _ => (one_div_pos.mpr (hg s)).le) (Finset.mem_univ t)
    have h2 := mul_le_mul_of_nonneg_left h1 (hg t).le
    rw [mul_one_div_cancel (hg t).ne'] at h2
    linarith [hg t]
  let A' : ℝ := ∑ t, ∑ x : Fin m, |P.exponent t x|
  have hA0 : 0 ≤ A' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA'bd : ∀ t x, |P.exponent t x| ≤ A' := fun t x =>
    (Finset.single_le_sum (f := fun y => |P.exponent t y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)).trans
      (Finset.single_le_sum (f := fun s => ∑ y, |P.exponent s y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ t))
  let c'' : ℝ := max 0 (Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ))
  have hc''0 : 0 ≤ c'' := le_max_left _ _
  have hsmall : (m : ℝ) * A' * Real.exp (-c'') ≤ μ / 2 := by
    have hXpos : 0 < 2 * ((m : ℝ) + 1) * (A' + 1) / μ :=
      div_pos (mul_pos (mul_pos two_pos (by positivity)) (by linarith)) hμ0
    have hexp : Real.exp (-c'') ≤ (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ := by
      calc Real.exp (-c'') ≤ Real.exp (-Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hXpos]
    have hmA : (m : ℝ) * A' ≤ ((m : ℝ) + 1) * (A' + 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    calc (m : ℝ) * A' * Real.exp (-c'')
        ≤ (m : ℝ) * A' * (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (Nat.cast_nonneg m) hA0)
      _ = (m : ℝ) * A' * μ / (2 * ((m : ℝ) + 1) * (A' + 1)) := by rw [inv_div]; ring
      _ ≤ μ / 2 := by
        rw [div_le_iff₀ (mul_pos (mul_pos two_pos (by positivity)) (by linarith))]
        nlinarith [mul_le_mul_of_nonneg_left hmA hμ0.le]
  let δ : ℝ := 1 / (2 * ((P.count : ℝ) * (Knum + Kden) + 1))
  have hδ0 : 0 < δ := one_div_pos.mpr (by positivity)
  let Zmin : ℝ := 2 * (Kfac + 1) / (μ * δ)
  have hZmin0 : 0 < Zmin := div_pos (by linarith) (mul_pos hμ0 hδ0)
  let Cl : ℝ := max 1 (Real.log Zmin)
  let Cy : ℝ := (|M| + 1) * Lfac + Kfac * ((m : ℝ) * A' * (2 / μ))
  let Cnd : ℝ := (P.count : ℝ) * ((|M| + 1) * Lnum * δ + Knum * Cy)
  let Cdd : ℝ := (P.count : ℝ) * ((|M| + 1) * Lden * δ + Kden * Cy)
  let WD : ℝ := 4 * (((|M| + 1) * Lu * (3 / 2) + Ku * Cnd) * (3 / 2) + Ku * (3 / 2) * Cdd)
  let Cd : ℝ := (∑ i : Fin Latt.count, Latt.multiple i) * (3 * Ku + WD)
  have hCy0 : 0 ≤ Cy := by positivity
  have hCd0 : 0 ≤ Cd := mul_nonneg (Finset.sum_nonneg fun i _ => (Latt.multiple_positive i).le)
    (by dsimp [WD, Cnd, Cdd]; positivity)
  let comps : List (RateExpression m × ℝ) :=
    (List.finRange m).map (fun l => (RateExpression.logarithm l, Cl)) ++
      ((List.product (List.finRange m) (List.finRange m)).filter (fun p => decide (p.1 < p.2))).map
        (fun p => (RateExpression.add (RateExpression.logarithm p.1)
          (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm p.2)), c''))
  have hchart : ∀ e ∈ comps, ChartComparison e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp h1; exact Or.inl ⟨l, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      exact Or.inr ⟨p.1, p.2, by simpa using (List.mem_filter.mp hp).2, rfl⟩
  refine ⟨Cd, ⟨comps⟩, hCd0, hchart, ?_⟩
  intro O T hT i u hu0O hready
  have hu0 : T.geometry.commonStart < u := hT.after u hu0O
  have hmemL : ∀ l : Fin m, Cl ≤ T.path.referenceLog l u := fun l =>
    hready _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩))
  have hgapR : ∀ x y : Fin m, x < y → T.path.referenceLog y u + c'' ≤ T.path.referenceLog x u := by
    intro x y hxy
    have h : c'' ≤ T.path.referenceLog x u + (-1) * T.path.referenceLog y u :=
      hready _ (List.mem_append_right _ (List.mem_map.mpr ⟨(x, y), List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨List.mem_finRange x, List.mem_finRange y⟩, by simpa using hxy⟩, rfl⟩))
    linarith
  have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu0
  have hbox := hT.mem_box u hu0O
  have hbg0 := hT.background u hu0O
  have hpu : T.value u ∈ Metric.ball (complexify b) X.radius :=
    (X.boxRoom_sub hbox).2
  have hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u := by
    intro x
    have hroom : (T.geometry.room true ⟨0, X.nodes_pos⟩).start < u := by
      rw [T.geometry.common_start]; exact hu0
    have hb := (T.geometry.real_rate_bounds true ⟨0, X.nodes_pos⟩ x u hroom).1
    have hL1 := T.geometry.reference_positive true ⟨0, X.nodes_pos⟩ x u hroom
    exact le_trans (div_nonneg (by linarith) T.geometry.constant_positive.le) hb
  have hΛj1 : 1 ≤ T.path.rate j u := columnSlope_one_le_rate T true j hu0
    ((le_max_left 1 _).trans (hmemL T.path.smallestNode))
  have hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧
      T.value v ∈ X.baseData.ordinaryDomain ∧
      ∀ l, X.baseExtension.background (T.value v) l =
        (T.path.referenceBackground v l : ℂ) := by
    filter_upwards [hT.window_open.mem_nhds hu0O] with v hvO
    have hv : T.geometry.commonStart < v := hT.after v hvO
    have hboxv := hT.mem_box v hvO
    have hbgv := hT.background v hvO
    exact ⟨lt_of_le_of_lt T.geometry.path_start hv,
      X.ball_inside (Metric.ball_subset_ball (by linarith [X.radius_pos]) (X.boxRoom_sub hboxv).2),
      hbgv⟩
  obtain ⟨Du, hdU, hUb, hDUb⟩ := columnSlope_ordinary_curve_deriv T hT hu0O
    (X.pole_coefficients ν hν).1 X.radius_pos hKu0 hLu0 hclosed hKub hLub hpu
  have hord_in : ∀ z : ℝ, complexOrdinaryPart (T.input z) = T.value z := fun z => by
    funext q; simp [complexOrdinaryPart, SweepColumn.input, SweepColumn.value, Fin.append_left]
  have hy_all : ∀ t : Fin P.count,
      ‖(P.pointAt j.val (T.input u)).1 t‖ ≤ δ ∧
      ∃ dy : ℂ, HasDerivAt (fun v : ℝ => (P.pointAt j.val (T.input v)).1 t) dy u ∧
        ‖dy‖ ≤ Cy * T.path.rate j u := by
    intro t
    by_cases hE : P.Early j.val t
    · refine ⟨by simp [FlagPresentation.pointAt, hE, hδ0.le], 0, ?_,
        by simpa only [norm_zero] using mul_nonneg hCy0 (hΛpos j)⟩
      simpa [FlagPresentation.pointAt, hE] using hasDerivAt_const u (0 : ℂ)
    · have hjf : j ≤ fidx t := Fin.le_def.mpr (not_lt.mp hE)
      have hKft_le : Kft t ≤ Kfac := Finset.single_le_sum (f := Kft) (fun _ _ => hKft0 _) (Finset.mem_univ t)
      have hLft_le : Lft t ≤ Lfac := Finset.single_le_sum (f := Lft) (fun _ _ => hLft0 _) (Finset.mem_univ t)
      obtain ⟨Df, hdF, hFb, hDFb⟩ := columnSlope_ordinary_curve_deriv T hT hu0O
        (P.factor_analytic t) X.radius_pos (hKft0 t) (hLft0 t) hclosedP (hKftb t) (hLftb t) hpu
      have hlow : ∀ x : Fin m, x < fidx t → P.exponent t x = 0 := fun x hx =>
        columnSlope_firstIndex_zero_of_lt x.isLt hx
      have hsmall_t : (m : ℝ) * A' * Real.exp (-c'') ≤ P.exponent t (fidx t) / 2 := by
        linarith [hμle t]
      have hpt_eq : ∀ z : ℝ, (P.pointAt j.val (T.input z)).1 t =
          flagShiftFrom X.baseExtension 0 (P.exponent t) (T.input z) *
            P.factor t (T.value z) := fun z => by
        simp [FlagPresentation.pointAt, hE, FlagPresentation.argument, hord_in]
      have hnorm_t : ‖(P.pointAt j.val (T.input u)).1 t‖ ≤ δ := by
        rw [hpt_eq u]
        have hb1 := columnSlope_shift_norm_le T X.baseExtension hstart hbg0 (P.exponent t)
          Kfac hKfac0 _ (hFb.trans hKft_le) (fidx t) (hg t) hlow A' c'' hA0
          (fun x _ => hA'bd t x) (fun x hx => hgapR (fidx t) x hx) hsmall_t
        have hcmp : Real.exp (-(P.exponent t (fidx t) / 2 * Real.exp (T.path.referenceLog (fidx t) u))) ≤
            Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog (fidx t) u))) :=
          Real.exp_le_exp.mpr (by nlinarith [hμle t, Real.exp_pos (T.path.referenceLog (fidx t) u)])
        refine (hb1.trans (mul_le_mul_of_nonneg_left hcmp hKfac0)).trans ?_
        apply columnSlope_small_exp Kfac δ μ _ hKfac0 hδ0 hμ0
        have hlog : Real.log Zmin ≤ T.path.referenceLog (fidx t) u :=
          (le_max_right _ _).trans (hmemL (fidx t))
        calc Zmin = Real.exp (Real.log Zmin) := (Real.exp_log hZmin0).symm
          _ ≤ Real.exp (T.path.referenceLog (fidx t) u) := Real.exp_le_exp.mpr hlog
      have hLder : ∀ l : Fin m, HasDerivAt (T.path.referenceLog l) (T.path.rate l u) u := fun l =>
        ((T.path.referenceLog_smooth l).differentiable (by simp)).differentiableAt.hasDerivAt
      have hd_shift := columnSlope_hasDerivAt_shift_mul (P.exponent t) T.path.referenceLog
        (fun l => T.path.rate l u) u hLder (fun v => P.factor t (T.value v)) Df hdF
      have hev_t : (fun v : ℝ => (P.pointAt j.val (T.input v)).1 t) =ᶠ[nhds u]
          fun v : ℝ => Complex.exp (-∑ l, (P.exponent t l : ℂ) * (Real.exp (T.path.referenceLog l v) : ℂ)) *
            P.factor t (T.value v) := by
        filter_upwards [hcolE] with v hv
        have hfl := columnSlope_flagScales_real T X.baseExtension hv.1 hv.2.2
        rw [hpt_eq v]
        unfold flagShiftFrom
        simp only [hfl, Nat.zero_le, ite_true]
      refine ⟨hnorm_t, _, hd_shift.congr_of_eventuallyEq hev_t, ?_⟩
      have hdb := columnSlope_shift_deriv_bound (P.exponent t) T.path.referenceLog
        (fun l => T.path.rate l u) u (fidx t) j (hg t) hlow A' c'' (hA'bd t)
        (fun l hl => hgapR (fidx t) l hl) hsmall_t hΛpos
        (fun l hfl => columnSlope_rate_le_of_le T true hu0 (hjf.trans hfl)) hΛj1
        (fun l => Real.exp_pos _) (fun v => P.factor t (T.value v)) Df
        Kfac ((|M| + 1) * Lfac) (hFb.trans hKft_le) (hDFb.trans (mul_le_mul_of_nonneg_left hLft_le (by positivity)))
      have h2μ : 2 / P.exponent t (fidx t) ≤ 2 / μ :=
        div_le_div_of_nonneg_left (by norm_num) hμ0 (hμle t)
      refine hdb.trans (mul_le_mul_of_nonneg_right ?_ (hΛpos j))
      dsimp [Cy]
      nlinarith [mul_nonneg hKfac0 (mul_nonneg (Nat.cast_nonneg m) hA0), h2μ]
  exact columnSlope_finish X ν hν j hjb T i u hu0 hpu hclosed hcolE
    Ku Lu Knum Lnum Kden Lden δ Cy hKu0 hLu0 hKnum0 hLnum0 hKden0 hLden0 hδ0 hCy0 rfl
    Knt Lnt hKnt0 hLnt0 hKntb hLntb Kdt Ldt hKdt0 hLdt0 hKdtb hLdtb rfl rfl rfl rfl
    hT hu0O hc''0 hgapR hΛpos hΛj1 Du hdU hUb hDUb hy_all

#print axioms MixedWeightedChart.column_slope

end Hilbert16.MixedLayers

import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Supported coupled sources and holomorphic rates

Source terms retain their owning inner bands. The coupled rate and logarithm
are assembled using the selected local cutoff formulas; comparisons with a
single current-band determination are made only on its owning piece.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter MeasureTheory
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A finite numerical narrowing uses only the original family's comparison
expressions, with increased numerical thresholds. -/
structure CoupledFarThreshold (G : CoupledFamily A E p ell) where
  threshold : RateThreshold m
  expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  packet_ready : ∀ i u, threshold.Ready (A.test i).path u →
    G.bounds.threshold.Ready (A.test i).path u

/-- Far-threshold readiness is read only at room points: past the common start
every room of the member has begun.
Source: 04-calculus.tex:48–53,66–70. -/
theorem CoupledFarThreshold.room_ready {G : CoupledFamily A E p ell} (H : CoupledFarThreshold G) :
    ∀ i u, (A.test i).geometry.commonStart < u → H.threshold.Ready (A.test i).path u →
      ∀ sign j, ((A.test i).geometry.room sign j).start < u := by
  intro i u hu _ sign j
  rw [(A.test i).geometry.common_start sign j]
  exact hu

/-- The level-`q` proxy domain: the points past the common start lying, on
both lateral sides of the real ray, below the side of band `q`. It is the
part of the level-`q` coupled domain (inner bands stopped at their joins, the
outer band `q` reaching its own side) between the two sides of band `q`.
Source: 03-separation.tex:270–294, 321–331. -/
def innerProxyDomain {P : FreePath F} (geometry : AngularGeometry P) (q : Fin m) : Set ℂ :=
  {z | geometry.commonStart < z.re ∧
    ∀ sign, signedHeight sign z < (geometry.room sign q).side z.re}

/-- Holomorphic proxies of the inner scales, at every inner level `q < p`.
On the level-`q` proxy domain past a common offset after the member window
start, past one far position and past the positions of the anchor-clock
comparisons of the far threshold, the scales of indices `q`
and `q + 1` have holomorphic proxies, one function across both lateral
determinations, and the scale of index `q` has a holomorphic lifted logarithm.
The errors are absolute and `o(1)`. Each band determination is compared on its
own band piece (its room, below the top of its collar, on the nonnegative side
of the real ray), up to the top of the collar of band `q`; on the collar of a
selected join both adjacent determinations are compared, since their rates
differ there by the exponentially small join error. One function serves the
index `l` at the levels `l - 1` and `l`. This is the proxy lemma applied at
each inner level, where the level-`q` growth step uses the barrier coordinate
`log Ẑ_q` and the divisor `exp (C' Ẑ_{q+1})`.
Source: 03-separation.tex:270–294, 321–433, 450–472; 04-calculus.tex:59–68. -/
structure CoupledInnerProxies (G : CoupledFamily A E p ell) where
  far : CoupledFarThreshold G
  offset : ℝ
  offset_nonnegative : 0 ≤ offset
  /-- The far position past which the proxies are cut, as in `CoupledQuantitativeControl.forward_ready`.
  See 04-calculus.tex:59–68. -/
  position : ℝ
  error : VanishingModulus
  scale : ι → Fin m → ℂ → ℂ
  logarithm : ι → Fin m → ℂ → ℂ
  /-- The two adjacent scales are holomorphic inside the restricted inner domain.
  See 03-separation.tex:321–362,1376–1392. -/
  scale_holomorphic : ∀ i q l, q < p → (l = q ∨ l.val = q.val + 1) →
    DifferentiableOn ℂ (scale i l) (innerProxyDomain (A.test i).geometry q ∩
      {z | (A.test i).workingAnchor - R.backstep + offset < z.re ∧ position < z.re ∧
        ∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
          (A.test i).path.anchor + e.2 < z.re})
  /-- The lifted logarithm is holomorphic on the same restricted domain.
  See 03-separation.tex:321–362,1376–1392. -/
  logarithm_holomorphic : ∀ i q, q < p →
    DifferentiableOn ℂ (logarithm i q) (innerProxyDomain (A.test i).geometry q ∩
      {z | (A.test i).workingAnchor - R.backstep + offset < z.re ∧ position < z.re ∧
        ∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
          (A.test i).path.anchor + e.2 < z.re})
  /-- Exponentiating that logarithm recovers the inner scale there.
  See 03-separation.tex:321–362,1376–1392. -/
  lifted_identity : ∀ i q z, q < p → z ∈ innerProxyDomain (A.test i).geometry q →
    z ∈ {z | (A.test i).workingAnchor - R.backstep + offset < z.re ∧ position < z.re ∧
      ∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < z.re} →
    Complex.exp (logarithm i q z) = scale i q z
  scale_approximation : ∀ i q l sign j z, q < p → (l = q ∨ l.val = q.val + 1) →
    j.val ≤ q.val + 1 → z ∈ innerProxyDomain (A.test i).geometry q →
    0 ≤ signedHeight sign z →
    signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
      ((A.test i).geometry.room sign q).collarWidth z.re →
    z ∈ ((A.test i).geometry.room sign j).domain →
    signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re →
    far.threshold.Ready (A.test i).path z.re →
    ‖scale i l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
      error.value z.re
  logarithm_approximation : ∀ i q sign j z, q < p → j ≤ q →
    z ∈ innerProxyDomain (A.test i).geometry q →
    0 ≤ signedHeight sign z →
    signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
      ((A.test i).geometry.room sign q).collarWidth z.re →
    z ∈ ((A.test i).geometry.room sign j).domain →
    signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re →
    far.threshold.Ready (A.test i).path z.re →
    ‖logarithm i q z - ((A.test i).geometry.determination sign j).logarithm q z‖ ≤
      error.value z.re

/-- Full finite-request controls for a fixed coupling. Besides bounded
geometry powers, the inner-source support and derivatives of the actual
selected join cutoffs are retained explicitly.
Source: 03-separation.tex:91–112,174–205,278–294,1335–1427. -/
structure CoupledQuantitativeControl (G : CoupledFamily A E p ell) where
  far : CoupledFarThreshold G
  raw_labels : ∀ sign j, j ≤ p →
    (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels
  retained_joins : ∀ j, j < p → j ∈ R.retainedJoins
  normalizations : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
    (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum =
        if j ≤ l ∧ l < p then ell l else 0
  zeroth : [] ∈ R.derivatives
  first : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives
  polylogPower : ℕ
  bufferPower : ℕ
  polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower
  buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower
  sideWeight : ℝ
  side_weight_bound : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight
  leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = epsilon j
  second_order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder
  /-- At positive depth the request keeps real Taylor agreement of the
  backgrounds through order two, so that two determinations on the same path
  differ in phase by `O(Λ |v|³)`, below the good-contour margin `ε / Λ` on the
  angular scale. Source: 02-flags.tex:735–760; 03-separation.tex:91–112. -/
  taylor_order : 0 < p.val → 2 ≤ R.taylorOrder
  widthPower : ℕ
  room_widths : ∀ i sign j u, (A.test i).geometry.commonStart < u →
    far.threshold.Ready (A.test i).path u →
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).sideWidth u ∧
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).collarWidth u
  marginConstant : ℝ
  marginConstant_positive : 0 < marginConstant
  /-- The good collar retains its quadratic cosine margin.
  Source: 02-flags.tex:581–597. -/
  side_margin : ∀ i sign j u, (A.test i).geometry.commonStart < u →
    far.threshold.Ready (A.test i).path u →
    epsilon j / (marginConstant * (A.test i).path.rate j u ^ 2) ≤
      ((A.test i).geometry.room sign j).collarWidth u
  /-- Every good collar is at most a quarter of the quadratic angular scale
  throughout its room. Source: 02-flags.tex:581–597; 03-separation.tex:284–290. -/
  collar_upper : 0 < p.val → ∀ i sign j u,
    ((A.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).collarWidth u ≤
      epsilon j / (4 * (A.test i).path.rate j u ^ 2)
  /-- At positive depth the safe-column improvement holds on a logarithmic
  window wider than the box of the inner maximum principle: the box has
  half-length `C₁ log (2 + D)` with a fixed `C₁ > 1`, so that its harmonic
  barrier pays the end loss. The window is a request constant, raised by
  later requests. Source: 03-separation.tex:483–494. -/
  collar_window : 0 < p.val → 2 ≤ R.collarWindowConstant
  domains_open : ∀ i sign, IsOpen (coupledDomain (A.test i).geometry sign p)
  value_overlap : ∀ i, Set.EqOn (G.packet i true).value (G.packet i false).value
    (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p)
  rate_overlap : ∀ i l, p ≤ l → Set.EqOn
    ((G.packet i true).rate l) ((G.packet i false).rate l)
      (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p)
  /-- The two lateral determinations share the actual central function: their
  first-band logarithms of the inner indices agree on the common central room.
  Source: 03-separation.tex:270–277. -/
  central_overlap : 0 < p.val → ∀ i (l : Fin m), l < p → Set.EqOn
    (((A.test i).geometry.determination true C.firstBand).logarithm l)
    (((A.test i).geometry.determination false C.firstBand).logarithm l)
    (((A.test i).geometry.room true C.firstBand).domain ∩
      ((A.test i).geometry.room false C.firstBand).domain)
  source_owned : ∀ i sign q z, (G.packet i sign).sourceBand q < p →
    z ∈ coupledDomain (A.test i).geometry sign p →
    ((G.packet i sign).source q).value z ≠ 0 →
    signedHeight sign z <
      ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).good z.re +
        ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).collarWidth z.re
  cutoffLoss : VanishingModulus
  join_cutoff_smooth : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z
  join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ cutoffLoss.value z.re * (A.test i).path.joinCost j z.re
  clock_comparison : ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.logarithm ⟨m - 1, by have hp := p.isLt; omega⟩
  gap_comparisons : ∀ j l : Fin m, j < l → ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l))
  /-- Forward readiness, in the order of quantifiers of 04-calculus.tex:59–68 with the fixed
  backsteps of 04-calculus.tex:40–43: the request and the family are fixed; then the threshold `H`,
  whose comparisons are among the family's expressions; then one far position `T`, which depends on
  `H` (on the values of its rate and gap comparisons) but on no member and on no time; then every
  member `i` and every time `u`. Past the member's own start, past `T`, and past the positions which
  the anchor-clock comparisons of `H` state, `H` is ready on the member's path. `T` is a condition of
  being far out, not a distance along the path.
  Source: 03-separation.tex:91–112,1335–1374,1380–1392; 04-calculus.tex:40–43,59–68. -/
  forward_ready : 0 < p.val → ∀ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
    ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      H.Ready (A.test i).path u
  /-- Past the first band, the inner scales have holomorphic proxies at every
  inner level. Source: 03-separation.tex:321–433, 450–472. -/
  inner_proxies : 0 < p.val → CoupledInnerProxies G

/-- The common start of an angular geometry is nonnegative: the smallest reference logarithm is
`e^u`, and every reference logarithm exceeds one past the common start. -/
theorem AngularGeometry.commonStart_nonneg_of_smallest {P : FreePath F} (geom : AngularGeometry P) :
    0 ≤ geom.commonStart := by
  by_contra hneg0
  have hneg : geom.commonStart < 0 := not_le.mp hneg0
  set u := geom.commonStart / 2 with hu
  have hu1 : geom.commonStart < u := by simp only [hu]; linarith
  have hu0 : u < 0 := by simp only [hu]; linarith
  have h1 := geom.reference_positive true P.smallestNode P.smallestNode u
    (by rw [geom.common_start]; exact hu1)
  rw [P.smallest_log u (lt_of_le_of_lt geom.path_start hu1)] at h1
  have : Real.exp u < 1 := (Real.exp_lt_exp.mpr hu0).trans_eq Real.exp_zero
  linarith

/-- The largest value of a list of comparisons, at least zero. -/
def RateThreshold.largestValue {m : ℕ} (H : RateThreshold m) : ℝ :=
  (H.comparisons.map Prod.snd).foldr max 0

theorem RateThreshold.largestValue_nonneg {m : ℕ} (H : RateThreshold m) : 0 ≤ H.largestValue := by
  unfold RateThreshold.largestValue
  induction H.comparisons with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.foldr_cons]; exact ih.trans (le_max_right _ _)

theorem RateThreshold.le_largestValue {m : ℕ} {H : RateThreshold m} {e : RateExpression m × ℝ}
    (he : e ∈ H.comparisons) : e.2 ≤ H.largestValue := by
  unfold RateThreshold.largestValue
  generalize H.comparisons = l at he ⊢
  induction l with
  | nil => simp at he
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | htail
    · exact le_max_left _ _
    · exact (ih htail).trans (le_max_right _ _)

/-- Readiness from each member's start at a far position, past the positions of the clock, gives
readiness as a distance after the common start: past the far position, the request's backstep and
the largest value of the threshold. -/
theorem ControlledPacketTests.forward_onset_of_far (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m)
    (h : ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      H.Ready (A.test i).path u) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ i u, (A.test i).geometry.commonStart + s ≤ u →
      H.Ready (A.test i).path u := by
  obtain ⟨T, hT⟩ := h
  have hb := R.backstep_nonnegative
  have hv := H.largestValue_nonneg
  refine ⟨max T 0 + R.backstep + H.largestValue, by linarith [le_max_right T 0], fun i u hu => ?_⟩
  have hc := (A.test i).geometry.commonStart_nonneg_of_smallest
  refine hT i u (by linarith [le_max_right T 0]) (by linarith [le_max_left T 0]) (fun e he _ => ?_)
  have ha := (A.test i).working_anchor_after_tuning
  have hw := (A.test i).geometry_backstep
  linarith [H.le_largestValue he, le_max_right T 0]

/-- The forward readiness of a control as a distance after the common start. -/
theorem CoupledQuantitativeControl.forward_ready_onset {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ i u, (A.test i).geometry.commonStart + s ≤ u →
      H.Ready (A.test i).path u :=
  A.forward_onset_of_far H (Q.forward_ready hp H hH)

/-- Finitely many controlled packet tests satisfy `forward_ready` for any
threshold whose comparison expressions belong to `A.threshold`: one far position serves them all. -/
theorem CoupledQuantitativeControl.forward_ready_far_of_finite [Finite ι]
    (A : ControlledPacketTests F b R ι) :
    ∀ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
      ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
        (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
          (A.test i).path.anchor + e.2 ≤ u) →
        H.Ready (A.test i).path u := by
  intro H hH
  have h_each : ∀ i : ι, ∀ᶠ T in atTop, ∀ u, T ≤ u → H.Ready (A.test i).path u := by
    intro i
    have hready : ∀ᶠ u in atTop, H.Ready (A.test i).path u := by
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hte⟩ := hH e he
      exact (hte ▸ A.comparisons_diverge i t ht).eventually (eventually_ge_atTop e.2)
    obtain ⟨U, hU⟩ := eventually_atTop.mp hready
    exact eventually_atTop.mpr ⟨U, fun T hT u hu => hU u (hT.trans hu)⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_all.mpr h_each)
  exact ⟨T, fun i u _ hu _ => hT T le_rfl i u hu⟩

/-- Finitely many controlled packet tests are ready for any threshold whose comparison expressions
belong to `A.threshold`, from a distance after the common start. -/
theorem CoupledQuantitativeControl.forward_ready_of_finite [Finite ι]
    (A : ControlledPacketTests F b R ι) :
    ∀ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
      ∃ s : ℝ, 0 ≤ s ∧ ∀ i u, (A.test i).geometry.commonStart + s ≤ u →
        H.Ready (A.test i).path u :=
  fun H hH => A.forward_onset_of_far H (CoupledQuantitativeControl.forward_ready_far_of_finite A H hH)

/-- An `ℕ`-indexed family whose clock-free thresholds are ready on the forward rays of its late
members and whose expressions are clock-free or the anchor clock satisfies `forward_ready`: the late
members are ready from their own starts, the clock by the stated positions, and the finitely many
early members by the divergence of their comparisons, at one far position.
Source: 03-separation.tex:91–112,1335–1374,1380–1392; 04-calculus.tex:40–43,59–68. -/
theorem CoupledQuantitativeControl.forward_ready_of_clock_split
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds)
    (clock_split : ∀ e ∈ A.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) :
    ∀ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
      ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
        (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
          (A.test i).path.anchor + e.2 ≤ u) →
        H.Ready (A.test i).path u := by
  classical
  intro H hH
  let Hfree : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hfree : Hfree.ClockFree := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hfreeH : ∀ e ∈ Hfree.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    fun e he => hH e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := forward Hfree hfree hfreeH R.backstep (by linarith)
  have head : ∀ q : Fin N, ∀ᶠ T in atTop, ∀ u, T ≤ u → H.Ready (A.test q.val).path u := by
    intro q
    have hready : ∀ᶠ u in atTop, H.Ready (A.test q.val).path u := by
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hte⟩ := hH e he
      exact (hte ▸ A.comparisons_diverge q.val t ht).eventually (eventually_ge_atTop e.2)
    obtain ⟨U, hU⟩ := eventually_atTop.mp hready
    exact eventually_atTop.mpr ⟨U, fun T hT u hu => hU u (hT.trans hu)⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_all.mpr head)
  refine ⟨T, fun q u hstart hTu hpos => ?_⟩
  by_cases hq : q < N
  · exact hT T le_rfl ⟨q, hq⟩ u hTu
  · intro e he
    obtain ⟨t, ht, hte⟩ := hH e he
    rcases clock_split t ht with hcf | hcl
    · have heF : e ∈ Hfree.comparisons :=
        List.mem_filter.mpr ⟨he, decide_eq_true (hte ▸ hcf)⟩
      have hw : (A.test q).workingAnchor - R.backstep ≤ u := by
        rw [← (A.test q).geometry_backstep]
        exact hstart
      exact hN q (not_lt.mp hq) u hw e heF
    · have hc : e.1 = RateExpression.sinceAnchor := hte.trans hcl
      have hposition := hpos e he hc
      rw [hc]
      simp only [RateExpression.eval]
      linarith

/-- One common integrable spare-cost envelope, chosen before weighting.
Source: 03-separation.tex:765–794,1335–1374. -/
structure CoupledSourceEnvelope (G : CoupledFamily A E p ell) where
  far : CoupledFarThreshold G
  costConstant : ℝ
  costConstant_positive : 0 < costConstant
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  double_exponential : ∀ i sign q z,
    z ∈ coupledDomain (A.test i).geometry sign p →
    far.threshold.Ready (A.test i).path z.re →
    ((G.packet i sign).source q).value z ≠ 0 →
    Real.exp (costConstant * Real.exp z.re) ≤ ((G.packet i sign).source q).cost z
  spare_cost : ∀ i sign q z,
    z ∈ coupledDomain (A.test i).geometry sign p →
    far.threshold.Ready (A.test i).path z.re →
    ((G.packet i sign).source q).value z ≠ 0 →
    Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) ≤
      amplitude * Real.exp (-z.re)

/-- The full domain contains both lateral determinations and their real
common analytic part. -/
def fullCoupledDomain {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) : Set ℂ :=
  {z | ∃ sign, z ∈ coupledDomain geometry sign p}

/-- Holomorphic proxies on a common narrowed full domain. The raw rate and
raw logarithm retain the actual selected cutoff interpolation on each collar.
The fixed backstep window is covered for eligible anchors, at positive depth
from one unit past the room start (the proxies live on a slightly smaller
domain); pointwise readiness alone does not assert full-forward admission.
Source: 03-separation.tex:321–433. -/
structure CoupledProxyFamily (G : CoupledFamily A E p ell) where
  far : CoupledFarThreshold G
  narrowing : ∀ i, AngularNarrowing (A.test i).geometry p
  domain_open : ∀ i, IsOpen (fullCoupledDomain (narrowing i).geometry p)
  ready : ∀ i z, z ∈ fullCoupledDomain (narrowing i).geometry p →
    far.threshold.Ready (A.test i).path z.re
  /-- Every admissible window is covered from one unit past its start. A window may start
  anywhere from the common start on once the far threshold is ready from one unit before it;
  the proxies are corrected only inside the window and live on a slightly smaller domain.
  Source: 03-separation.tex:91–112,321–325,336–343,430; 04-calculus.tex:46–57. -/
  full_forward : ∀ i a, (A.test i).geometry.commonStart ≤ a →
    (∀ u, a - 1 ≤ u → far.threshold.Ready (A.test i).path u) →
    ∀ u, a + 1 ≤ u → (u : ℂ) ∈ fullCoupledDomain (narrowing i).geometry p
  sideWeight : ℝ
  side_weight_bound : ∀ i, (narrowing i).geometry.sideWeight ≤ sideWeight
  value : ι → ℂ → ℂ
  /-- The proxy value is read on the forward window of its member: after its
  window start, where its own comparisons are ready.
  Source: 03-separation.tex:91–112,321–433. -/
  value_continuous : ∀ i,
    ContinuousOn (value i) (closure (fullCoupledDomain (narrowing i).geometry p) ∩
      {z | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
        far.threshold.Ready (A.test i).path z.re})
  /-- The coupled value is smooth in the interior past the prescribed left endpoint.
  See 03-separation.tex:321–362,822–851,1380–1392. -/
  value_smooth : ∀ i, ContDiffOn ℝ 1 (value i)
    (fullCoupledDomain (narrowing i).geometry p ∩
      {z | (A.test i).workingAnchor - R.backstep < z.re})
  value_on : ∀ i sign, Set.EqOn (value i) (G.packet i sign).value
    (coupledDomain (narrowing i).geometry sign p)
  rawRate : ι → Fin m → ℂ → ℂ
  rate_on : ∀ i sign l, p ≤ l → Set.EqOn (rawRate i l) ((G.packet i sign).rate l)
    (coupledDomain (narrowing i).geometry sign p)
  rawLog : ι → Fin m → ℂ → ℂ
  raw_log_piece : ∀ i sign j l z, j ≤ p →
    z ∈ coupledInterior (A.test i).geometry sign j p →
    z ∈ coupledDomain (narrowing i).geometry sign p →
    rawLog i l z = ((A.test i).geometry.determination sign j).logarithm l z
  raw_log_join : ∀ i sign j (hj : j < p) l z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    z ∈ coupledDomain (narrowing i).geometry sign p →
    rawLog i l z =
      (1 - ((G.packet i sign).joinRule j hj).value z) *
        ((A.test i).geometry.determination sign j).logarithm l z +
      ((G.packet i sign).joinRule j hj).value z *
        ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm l z
  scale : ι → Fin m → ℂ → ℂ
  logarithm : ι → Fin m → ℂ → ℂ
  scale_holomorphic : ∀ i l, p ≤ l →
    AnalyticOnNhd ℂ (scale i l) (closure (fullCoupledDomain (narrowing i).geometry p))
  logarithm_holomorphic : ∀ i l, p ≤ l ∨ l.val + 1 = p.val →
    AnalyticOnNhd ℂ (logarithm i l) (closure (fullCoupledDomain (narrowing i).geometry p))
  lifted_identity : ∀ i l z, p ≤ l → z ∈ fullCoupledDomain (narrowing i).geometry p →
    Complex.exp (logarithm i l z) = scale i l z
  error : VanishingModulus
  scale_approximation : ∀ i l z, p ≤ l →
    z ∈ fullCoupledDomain (narrowing i).geometry p →
    ‖scale i l z - rawRate i l z‖ ≤ error.value z.re
  logarithm_approximation : ∀ i l z, p ≤ l ∨ l.val + 1 = p.val →
    z ∈ fullCoupledDomain (narrowing i).geometry p →
    ‖logarithm i l z - rawLog i l z‖ ≤ error.value z.re
  comparison : ℝ
  comparison_positive : 0 < comparison
  scale_real_bound : ∀ i z, z ∈ closure (fullCoupledDomain (narrowing i).geometry p) →
    (scale i p z).re ≤ comparison * (A.test i).path.scale p z.re
  barrier_bound : ∀ i z, z ∈ closure (fullCoupledDomain (narrowing i).geometry p) →
    (scale i p z - ((narrowing i).geometry.sideWeight : ℂ) *
      ∑ l ∈ Finset.univ.filter (p < ·), scale i l z -
        scale i p z / Complex.exp (((narrowing i).geometry.sidePower : ℂ) *
          Complex.log (logarithm i p z))).re ≤ comparison * (A.test i).path.scale p z.re
  side_defining : ∀ i sign z, z ∈ closure (coupledDomain (narrowing i).geometry sign p) →
    (narrowing i).geometry.sideDefining sign p z =
      scale i p z - ((narrowing i).geometry.sideWeight : ℂ) *
        ∑ l ∈ Finset.univ.filter (p < ·), scale i l z -
          scale i p z / Complex.exp (((narrowing i).geometry.sidePower : ℂ) *
            Complex.log (logarithm i p z))
  positive : ∀ i z, z ∈ fullCoupledDomain (narrowing i).geometry p →
    0 < (scale i p z - ((narrowing i).geometry.sideWeight : ℂ) *
      ∑ l ∈ Finset.univ.filter (p < ·), scale i l z -
        scale i p z / Complex.exp (((narrowing i).geometry.sidePower : ℂ) *
          Complex.log (logarithm i p z))).re
  side_fringe : ∀ i z,
    z ∈ frontier (fullCoupledDomain (narrowing i).geometry p) →
    (scale i p z - ((narrowing i).geometry.sideWeight : ℂ) *
      ∑ l ∈ Finset.univ.filter (p < ·), scale i l z -
        scale i p z / Complex.exp (((narrowing i).geometry.sidePower : ℂ) *
          Complex.log (logarithm i p z))).re = 0 →
    ∃ sign, z ∈ coupledDomain (A.test i).geometry sign p ∧
      z ∈ ((A.test i).geometry.room sign p).fringe

namespace CoupledProxyFamily

variable {G : CoupledFamily A E p ell}

def domain (B : CoupledProxyFamily G) (i : ι) : Set ℂ :=
  fullCoupledDomain (B.narrowing i).geometry p

def barrier (B : CoupledProxyFamily G) (i : ι) (z : ℂ) : ℂ :=
  B.scale i p z - ((B.narrowing i).geometry.sideWeight : ℂ) *
    ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l z -
      B.scale i p z / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
        Complex.log (B.logarithm i p z))

def x (B : CoupledProxyFamily G) (i : ι) (z : ℂ) : ℝ := (B.barrier i z).re

/-- A cut to the right of a ready column in the window keeps its closure in the window.
See 03-separation.tex:321–362,822–851,1380–1392. -/
theorem cut_closure_window (B : CoupledProxyFamily G) (i : ι) {left : ℝ}
    (hleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u) :
    closure (B.domain i ∩ {w : ℂ | left < w.re}) ⊆
      closure (fullCoupledDomain (B.narrowing i).geometry p) ∩
        {z | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
          B.far.threshold.Ready (A.test i).path z.re} := by
  intro z hz
  have hc : closure (B.domain i ∩ {w : ℂ | left < w.re}) ⊆ {w : ℂ | left ≤ w.re} :=
    closure_minimal (fun w hw => show left ≤ w.re from le_of_lt hw.2)
      (isClosed_le continuous_const Complex.continuous_re)
  exact ⟨closure_mono Set.inter_subset_left hz, hleft.trans (hc hz), hready _ (hc hz)⟩

/-- A cut to the right of a column in the window lies in the open window.
See 03-separation.tex:321–362,822–851,1380–1392. -/
theorem cut_window (B : CoupledProxyFamily G) (i : ι) {left : ℝ}
    (hleft : (A.test i).workingAnchor - R.backstep ≤ left) :
    B.domain i ∩ {w : ℂ | left < w.re} ⊆
      fullCoupledDomain (B.narrowing i).geometry p ∩
        {z | (A.test i).workingAnchor - R.backstep < z.re} :=
  fun _ hz => ⟨hz.1, lt_of_le_of_lt hleft hz.2⟩


/-- Eligible members cover their backstep window from one unit past its start: the window
at the working anchor starts at the common start. The margin premise is kept for readers
of the earlier form; it holds automatically. -/
theorem full_forward_of_eligible (B : CoupledProxyFamily G) (i : ι)
    (h : (A.test i).BackstepEligible B.far.threshold) (u : ℝ)
    (hu : (A.test i).workingAnchor - R.backstep + 1 ≤ u)
    (_hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ u) :
    (u : ℂ) ∈ fullCoupledDomain (B.narrowing i).geometry p :=
  B.full_forward i _ (A.test i).geometry_backstep.le h.2 u hu

end CoupledProxyFamily

/-- Growth on the corrected full domain, including the actual proxy side.
Each member is estimated from its window start moved by the growth backstep.
The safe column remains an individual choice within a common search interval.
Source: 03-separation.tex:91–112,435–500,799–820,1376–1394. -/
structure CoupledProxyGrowth (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) where
  far : CoupledFarThreshold G
  proxy_ready : ∀ i u, far.threshold.Ready (A.test i).path u →
    B.far.threshold.Ready (A.test i).path u
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  backstep_root : p.val = 0 → backstep = 0
  backstep_pos : 0 < p.val → 1 ≤ backstep
  constant : ℝ
  constant_positive : 0 < constant
  /-- The coupled growth estimate starts after the fixed loss of backward time.
  See 03-separation.tex:435–448,1380–1392. -/
  growth : ∀ i z, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
    (A.test i).workingAnchor - R.backstep + backstep ≤ z.re →
    logPlusNorm (B.value i z) ≤ constant * (B.scale i p z).re +
      constant * (A.test i).path.enteringExceptional p
  /-- The side estimate removes the entering exceptional term on that interval.
  See 03-separation.tex:435–448,1380–1392. -/
  side_growth : ∀ i z, z ∈ frontier (B.domain i) → B.x i z = 0 →
    far.threshold.Ready (A.test i).path z.re →
    (A.test i).workingAnchor - R.backstep + backstep < z.re →
    logPlusNorm (B.value i z) ≤ constant * (B.scale i p z).re
  /-- Choose a common safe column for the two sides beyond the fixed backstep.
  See 03-separation.tex:435–448,1380–1392. -/
  safe_columns : ∀ i a, (A.test i).workingAnchor - R.backstep + backstep ≤ a →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), far.threshold.Ready (A.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), ∀ z ∈ closure (B.domain i), z.re = u →
      logPlusNorm (B.value i z) ≤ constant * (B.scale i p z).re

end Hilbert16.Blueprint

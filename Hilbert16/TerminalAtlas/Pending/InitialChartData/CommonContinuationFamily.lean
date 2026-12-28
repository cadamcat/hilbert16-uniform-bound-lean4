import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ChartHorizontalPhase
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonControlledContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryConstruction
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonOrdinaryContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonTestGeometry
/-! # Uniform same-path families after a common geometric shift -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {Tag : Type} {core : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
  {Av : PacketAvailability core plan} {R W : PacketRequest m n k b}
  {S : SelectedHistoryFamily Av 2 R}

open private chartPathControlFrom_of_same
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

/-- Every certified family admits controlled tests at all sufficiently large
common shifts for a fixed later request, retaining its full chart controls
and the same side powers. Source: 02-flags.tex:602 to 634; 03-separation.tex:91 to 112. -/
theorem commonContinuationFamily_exists_sidePower (hm : 0 < m)
    (S : SelectedHistoryFamily Av 2 R)
    (heps : ∀ q j, (S.family.test q).geometry.epsilon j ≤ 1 / 2)
    (hrooms0 : ∀ q, ChartTestRooms E (S.family.test q))
    (W : PacketRequest m n k b) (hlater : LaterRequestExtension R W)
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ baseShift : ℝ, 0 ≤ baseShift ∧
      W.backstep ≤ R.backstep + baseShift ∧
      ∃ Tf : ControlledPacketTests F b W
          ({shift : ℝ // baseShift ≤ shift} × ℕ),
        Tf.threshold.comparisons = S.family.threshold.comparisons ++
          [(RateExpression.sinceAnchor, (0 : ℝ))] ∧
        (∀ x, (Tf.test x).path = (S.family.test x.2).path) ∧
        (∀ x, (Tf.test x).ordinary.value = (S.family.test x.2).ordinary.value) ∧
        (∀ x, (Tf.test x).workingAnchor = (S.family.test x.2).workingAnchor + x.1.val) ∧
        (∀ x, (Tf.test x).geometry.commonStart =
          (S.family.test x.2).workingAnchor + x.1.val - W.backstep) ∧
        (∀ x, ChartTestRooms E (Tf.test x)) ∧
        (∀ x sign j z, z ∈ ((Tf.test x).geometry.room sign j).domain →
          ChartLogRegion (Tf.test x).path j z) ∧
        (∀ x, ∃ Cx : ChartPathContext E (Tf.test x).path (Tf.test x).ordinary.value,
          ∀ sign j, (Tf.test x).geometry.determination sign j =
            chartDetermination E (Tf.test x).path (Tf.test x).ordinary.value Cx.region
              Cx.region_open Cx.analytic) ∧
        (∀ x j, (Tf.test x).geometry.epsilon j ≤ 1 / 2) ∧
        (∀ x sign j, j ∈ R.retainedJoins →
          (Tf.test x).geometry.epsilon j = (S.family.test x.2).geometry.epsilon j ∧
          (∀ u, ((Tf.test x).geometry.room sign j).start < u →
            ((S.family.test x.2).geometry.room sign j).start < u →
            ((Tf.test x).geometry.room sign j).good u =
              ((S.family.test x.2).geometry.room sign j).good u) ∧
          (∀ z, z ∈ ((Tf.test x).geometry.room sign j).collar →
            ((S.family.test x.2).geometry.room sign j).start < z.re →
            z ∈ ((S.family.test x.2).geometry.room sign j).collar)) ∧
        (∀ x (j : Fin m) u, (Tf.test x).geometry.commonStart < u →
          (Tf.test x).path.referenceLog j u ≤ 2 * (Tf.test x).path.rate j u) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          Nonempty (UniformFamilyControls (Tf.reindex (fun q => (shift, q))))) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          UniformHorizontalPhase (Tf.reindex (fun q => (shift, q)))) ∧
        ChartFamilyStarts E Tf.test ∧
        (∀ x, (Tf.test x).geometry.sidePower = (S.family.test x.2).geometry.sidePower) := by
  classical
  obtain ⟨D, ordinaryTaylor⟩ :=
    commonContinuationGeometry_exists_withTaylor hm S heps W hlater hstarts
  obtain ⟨O⟩ := commonContinuationOrdinary_exists D
  obtain ⟨Tf, ht, hthreshold⟩ := commonContinuationControlled_exists D O hval hrooms0 ordinaryTaylor
  let t' := commonContinuationTest D O hval
  have hold := commonGeometry_oldStart S
  have hslack := commonGeometry_slack D
  have hO'v := O.value_eq
  obtain ⟨hrooms, hlog, hcx, -, -⟩ := commonContinuationTest_properties D O hval hrooms0
  have hcontrols : ∀ shift : {shift : ℝ // D.baseShift ≤ shift},
      Nonempty (UniformFamilyControls (Tf.reindex (fun q => (shift, q)))) := by
    intro shift
    refine ⟨{
      start := 0
      start_bound := fun q => ?_
      path_bound := fun q => ?_
      polylogPower := D.power
      polylog_bound := fun q => ?_
      bufferPower := D.bufferPower
      buffer_bound := fun q => ?_
      sideWeight := D.sideWeight
      side_weight_bound := fun q => ?_
      epsilon := D.epsilon
      epsilon_positive := D.epsilon_positive
      epsilon_fixed := fun q j => ?_
    }⟩
    all_goals (dsimp only [ControlledPacketTests.reindex]; rw [ht])
    · change (D.geometry (shift, q)).commonStart ≤
        max (max (S.family.test q).path.start
          ((S.family.test q).workingAnchor + ↑shift -
            W.backstep)) 0
      rw [D.geometry_start (shift, q)]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · change (S.family.test q).path.start ≤
        max ((S.family.test q).workingAnchor + ↑shift -
          W.backstep) 0
      have hp := (D.geometry (shift, q)).path_start
      rw [D.geometry_start (shift, q)] at hp
      exact le_max_of_le_left hp
    · change (D.geometry (shift, q)).polylogPower ≤ D.power
      exact le_of_eq (D.geometry_power (shift, q))
    · change (D.geometry (shift, q)).bufferPower ≤ D.bufferPower
      exact le_of_eq (D.geometry_buffer (shift, q))
    · change (D.geometry (shift, q)).sideWeight ≤ D.sideWeight
      exact le_of_eq (D.geometry_weight (shift, q))
    · change (D.geometry (shift, q)).epsilon j = D.epsilon j
      exact congr_fun (D.geometry_epsilon (shift, q)) j
  have hphase : ∀ shift : {shift : ℝ // D.baseShift ≤ shift},
      UniformHorizontalPhase (Tf.reindex (fun q => (shift, q))) := by
    intro shift
    refine ⟨D.constant * 2 ^ D.power + D.power + 1, D.time, fun q sign j z hz hzU => ?_⟩
    dsimp only [ControlledPacketTests.reindex] at hz ⊢
    rw [ht] at hz ⊢
    change |fderiv ℝ (fun w => (((D.geometry (shift, q)).determination sign j).logarithm j w).im)
        z 1| ≤
      Real.exp ((D.constant * 2 ^ D.power + D.power + 1) *
        (S.family.test q).path.referenceLog j z.re)
    rw [D.geometry_determination (shift, q) sign j]
    exact chartDetermination_horizontal_phase_le E (S.family.test q).path
      (D.controls q).context.region_open (D.controls q).context.analytic
      (D.controls q).estimates (D.controls q).constant_bound (D.controls q).power_bound
      j z ((D.geometry_rooms (shift, q) sign j z hz).2.1)
      (((D.controls q).error_bound z.re).trans
        ((D.error_small z.re (le_of_lt hzU)).trans (by norm_num)))
  have hfamily : ChartFamilyStarts E t' := by
    refine ⟨?_, hstarts.2.restrictForward (fun i => i.2) hO'v ?_ ?_⟩
    · intro N
      obtain ⟨J', M', width', C'', p', err', exc', jm', h1, h2, h3, hc'⟩ := hstarts.1 N
      refine ⟨J', M', width', C'', p', err', exc', jm', h1, h2, h3, fun i S₀ hS₀ => ?_⟩
      exact chartPathControlFrom_of_same (S.family.test i.2) (t' i) rfl (hO'v i)
        (fun sign j => heq_of_eq ((D.geometry_determination i sign j).trans
          ((D.controls i.2).determination sign j).symm))
        (hc' i.2 S₀ (by
          have hsh : 0 ≤ i.1.val := le_trans D.baseShift_nonnegative i.1.property
          linarith))
    · intro i
      change _ ≤ (S.family.test i.2).workingAnchor + i.1.val
      linarith [i.1.property, D.baseShift_nonnegative]
    · intro i z front inside
      change z ∈ (O.ordinary i).domain
      rw [O.domain_eq i]
      refine ⟨inside, ?_⟩
      change (D.geometry i).commonStart - 1 < z.re
      rw [D.geometry_start i]
      exact (by
        change (S.family.test i.2).workingAnchor + i.1.val ≤ z.re at front
        linarith [W.backstep_positive])
  refine ⟨D.baseShift, D.baseShift_nonnegative, D.backstep, Tf, hthreshold, ?_⟩
  rw [ht]
  exact ⟨fun _ => rfl, hO'v, fun _ => rfl, D.geometry_start, hrooms, hlog, hcx,
    fun x j => by rw [D.geometry_epsilon x]; exact D.epsilon_half j,
    fun x sign j hj => ⟨by rw [D.geometry_epsilon x]; exact D.epsilon_retained x.2 j hj,
      fun u hu _ => D.geometry_good x sign j (D.epsilon_retained x.2 j hj) u (by
        rwa [(D.geometry x).common_start sign j] at hu),
      fun z hz _ => D.geometry_collar x sign j (D.epsilon_retained x.2 j hj) z hz⟩,
    fun x j u hu => by
      have := hold x.2
      have := hslack x
      rw [D.geometry_start x] at hu
      exact S.rate x.2 j u (by linarith),
    hcontrols, hphase, hfamily, D.geometry_sidePower⟩

/-- Every certified family admits controlled tests at all sufficiently large
common shifts for a fixed later request, retaining its full chart controls.
Source: 03-separation.tex:1211 to 1299. -/
theorem commonContinuationFamily_exists (hm : 0 < m)
    (S : SelectedHistoryFamily Av 2 R)
    (heps : ∀ q j, (S.family.test q).geometry.epsilon j ≤ 1 / 2)
    (hrooms0 : ∀ q, ChartTestRooms E (S.family.test q))
    (W : PacketRequest m n k b) (hlater : LaterRequestExtension R W)
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ baseShift : ℝ, 0 ≤ baseShift ∧
      W.backstep ≤ R.backstep + baseShift ∧
      ∃ Tf : ControlledPacketTests F b W
          ({shift : ℝ // baseShift ≤ shift} × ℕ),
        Tf.threshold.comparisons = S.family.threshold.comparisons ++
          [(RateExpression.sinceAnchor, (0 : ℝ))] ∧
        (∀ x, (Tf.test x).path = (S.family.test x.2).path) ∧
        (∀ x, (Tf.test x).ordinary.value = (S.family.test x.2).ordinary.value) ∧
        (∀ x, (Tf.test x).workingAnchor = (S.family.test x.2).workingAnchor + x.1.val) ∧
        (∀ x, (Tf.test x).geometry.commonStart =
          (S.family.test x.2).workingAnchor + x.1.val - W.backstep) ∧
        (∀ x, ChartTestRooms E (Tf.test x)) ∧
        (∀ x sign j z, z ∈ ((Tf.test x).geometry.room sign j).domain →
          ChartLogRegion (Tf.test x).path j z) ∧
        (∀ x, ∃ Cx : ChartPathContext E (Tf.test x).path (Tf.test x).ordinary.value,
          ∀ sign j, (Tf.test x).geometry.determination sign j =
            chartDetermination E (Tf.test x).path (Tf.test x).ordinary.value Cx.region
              Cx.region_open Cx.analytic) ∧
        (∀ x j, (Tf.test x).geometry.epsilon j ≤ 1 / 2) ∧
        (∀ x sign j, j ∈ R.retainedJoins →
          (Tf.test x).geometry.epsilon j = (S.family.test x.2).geometry.epsilon j ∧
          (∀ u, ((Tf.test x).geometry.room sign j).start < u →
            ((S.family.test x.2).geometry.room sign j).start < u →
            ((Tf.test x).geometry.room sign j).good u =
              ((S.family.test x.2).geometry.room sign j).good u) ∧
          (∀ z, z ∈ ((Tf.test x).geometry.room sign j).collar →
            ((S.family.test x.2).geometry.room sign j).start < z.re →
            z ∈ ((S.family.test x.2).geometry.room sign j).collar)) ∧
        (∀ x (j : Fin m) u, (Tf.test x).geometry.commonStart < u →
          (Tf.test x).path.referenceLog j u ≤ 2 * (Tf.test x).path.rate j u) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          Nonempty (UniformFamilyControls (Tf.reindex (fun q => (shift, q))))) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          UniformHorizontalPhase (Tf.reindex (fun q => (shift, q)))) ∧
        ChartFamilyStarts E Tf.test := by
  obtain ⟨shift, nonnegative, backstep, Tf, threshold, path, ordinary, anchor, start, rooms,
    logarithm, context, angle, retained, rate, controls, phase, starts, _⟩ :=
    commonContinuationFamily_exists_sidePower hm S heps hrooms0 W hlater hval hstarts
  exact ⟨shift, nonnegative, backstep, Tf, threshold, path, ordinary, anchor, start, rooms,
    logarithm, context, angle, retained, rate, controls, phase, starts⟩

/-- The common shifted family remains in the corresponding old angular rooms.
Source: `03-separation.tex:91–112,413–433`; `04-calculus.tex:46–77`. -/
theorem commonContinuationFamily_withDomains (hm : 0 < m)
    (S : SelectedHistoryFamily Av 2 R)
    (heps : ∀ q j, (S.family.test q).geometry.epsilon j ≤ 1 / 2)
    (hrooms0 : ∀ q, ChartTestRooms E (S.family.test q))
    (W : PacketRequest m n k b) (hlater : LaterRequestExtension R W)
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ baseShift : ℝ, 0 ≤ baseShift ∧
      W.backstep ≤ R.backstep + baseShift ∧
      ∃ Tf : ControlledPacketTests F b W
          ({shift : ℝ // baseShift ≤ shift} × ℕ),
        Tf.threshold.comparisons = S.family.threshold.comparisons ++
          [(RateExpression.sinceAnchor, (0 : ℝ))] ∧
        (∀ x, (Tf.test x).path = (S.family.test x.2).path) ∧
        (∀ x, (Tf.test x).ordinary.value = (S.family.test x.2).ordinary.value) ∧
        (∀ x, (Tf.test x).workingAnchor = (S.family.test x.2).workingAnchor + x.1.val) ∧
        (∀ x, (Tf.test x).geometry.commonStart =
          (S.family.test x.2).workingAnchor + x.1.val - W.backstep) ∧
        (∀ x, ChartTestRooms E (Tf.test x)) ∧
        (∀ x sign j z, z ∈ ((Tf.test x).geometry.room sign j).domain →
          ChartLogRegion (Tf.test x).path j z) ∧
        (∀ x, ∃ Cx : ChartPathContext E (Tf.test x).path (Tf.test x).ordinary.value,
          ∀ sign j, (Tf.test x).geometry.determination sign j =
            chartDetermination E (Tf.test x).path (Tf.test x).ordinary.value Cx.region
              Cx.region_open Cx.analytic) ∧
        (∀ x j, (Tf.test x).geometry.epsilon j ≤ 1 / 2) ∧
        (∀ x sign j, j ∈ R.retainedJoins →
          (Tf.test x).geometry.epsilon j = (S.family.test x.2).geometry.epsilon j ∧
          (∀ u, ((Tf.test x).geometry.room sign j).start < u →
            ((S.family.test x.2).geometry.room sign j).start < u →
            ((Tf.test x).geometry.room sign j).good u =
              ((S.family.test x.2).geometry.room sign j).good u) ∧
          (∀ z, z ∈ ((Tf.test x).geometry.room sign j).collar →
            ((S.family.test x.2).geometry.room sign j).start < z.re →
            z ∈ ((S.family.test x.2).geometry.room sign j).collar)) ∧
        (∀ x (j : Fin m) u, (Tf.test x).geometry.commonStart < u →
          (Tf.test x).path.referenceLog j u ≤ 2 * (Tf.test x).path.rate j u) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          Nonempty (UniformFamilyControls (Tf.reindex (fun q => (shift, q))))) ∧
        (∀ shift : {shift : ℝ // baseShift ≤ shift},
          UniformHorizontalPhase (Tf.reindex (fun q => (shift, q)))) ∧
        ChartFamilyStarts E Tf.test ∧
        (∀ x sign j, ((Tf.test x).geometry.room sign j).domain ⊆
          ((S.family.test x.2).geometry.room sign j).domain) := by
  classical
  obtain ⟨D, ordinaryTaylor⟩ :=
    commonContinuationGeometry_exists_withTaylor hm S heps W hlater hstarts
  obtain ⟨O⟩ := commonContinuationOrdinary_exists D
  obtain ⟨Tf, ht, hthreshold⟩ := commonContinuationControlled_exists D O hval hrooms0 ordinaryTaylor
  let t' := commonContinuationTest D O hval
  have hold := commonGeometry_oldStart S
  have hslack := commonGeometry_slack D
  have hO'v := O.value_eq
  obtain ⟨hrooms, hlog, hcx, -, -⟩ := commonContinuationTest_properties D O hval hrooms0
  have hcontrols : ∀ shift : {shift : ℝ // D.baseShift ≤ shift},
      Nonempty (UniformFamilyControls (Tf.reindex (fun q => (shift, q)))) := by
    intro shift
    refine ⟨{
      start := 0
      start_bound := fun q => ?_
      path_bound := fun q => ?_
      polylogPower := D.power
      polylog_bound := fun q => ?_
      bufferPower := D.bufferPower
      buffer_bound := fun q => ?_
      sideWeight := D.sideWeight
      side_weight_bound := fun q => ?_
      epsilon := D.epsilon
      epsilon_positive := D.epsilon_positive
      epsilon_fixed := fun q j => ?_
    }⟩
    all_goals (dsimp only [ControlledPacketTests.reindex]; rw [ht])
    · change (D.geometry (shift, q)).commonStart ≤
        max (max (S.family.test q).path.start
          ((S.family.test q).workingAnchor + ↑shift -
            W.backstep)) 0
      rw [D.geometry_start (shift, q)]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · change (S.family.test q).path.start ≤
        max ((S.family.test q).workingAnchor + ↑shift -
          W.backstep) 0
      have hp := (D.geometry (shift, q)).path_start
      rw [D.geometry_start (shift, q)] at hp
      exact le_max_of_le_left hp
    · change (D.geometry (shift, q)).polylogPower ≤ D.power
      exact le_of_eq (D.geometry_power (shift, q))
    · change (D.geometry (shift, q)).bufferPower ≤ D.bufferPower
      exact le_of_eq (D.geometry_buffer (shift, q))
    · change (D.geometry (shift, q)).sideWeight ≤ D.sideWeight
      exact le_of_eq (D.geometry_weight (shift, q))
    · change (D.geometry (shift, q)).epsilon j = D.epsilon j
      exact congr_fun (D.geometry_epsilon (shift, q)) j
  have hphase : ∀ shift : {shift : ℝ // D.baseShift ≤ shift},
      UniformHorizontalPhase (Tf.reindex (fun q => (shift, q))) := by
    intro shift
    refine ⟨D.constant * 2 ^ D.power + D.power + 1, D.time, fun q sign j z hz hzU => ?_⟩
    dsimp only [ControlledPacketTests.reindex] at hz ⊢
    rw [ht] at hz ⊢
    change |fderiv ℝ (fun w => (((D.geometry (shift, q)).determination sign j).logarithm j w).im)
        z 1| ≤
      Real.exp ((D.constant * 2 ^ D.power + D.power + 1) *
        (S.family.test q).path.referenceLog j z.re)
    rw [D.geometry_determination (shift, q) sign j]
    exact chartDetermination_horizontal_phase_le E (S.family.test q).path
      (D.controls q).context.region_open (D.controls q).context.analytic
      (D.controls q).estimates (D.controls q).constant_bound (D.controls q).power_bound
      j z ((D.geometry_rooms (shift, q) sign j z hz).2.1)
      (((D.controls q).error_bound z.re).trans
        ((D.error_small z.re (le_of_lt hzU)).trans (by norm_num)))
  have hfamily : ChartFamilyStarts E t' := by
    refine ⟨?_, hstarts.2.restrictForward (fun i => i.2) hO'v ?_ ?_⟩
    · intro N
      obtain ⟨J', M', width', C'', p', err', exc', jm', h1, h2, h3, hc'⟩ := hstarts.1 N
      refine ⟨J', M', width', C'', p', err', exc', jm', h1, h2, h3, fun i S₀ hS₀ => ?_⟩
      exact chartPathControlFrom_of_same (S.family.test i.2) (t' i) rfl (hO'v i)
        (fun sign j => heq_of_eq ((D.geometry_determination i sign j).trans
          ((D.controls i.2).determination sign j).symm))
        (hc' i.2 S₀ (by
          have hsh : 0 ≤ i.1.val := le_trans D.baseShift_nonnegative i.1.property
          linarith))
    · intro i
      change _ ≤ (S.family.test i.2).workingAnchor + i.1.val
      linarith [i.1.property, D.baseShift_nonnegative]
    · intro i z front inside
      change z ∈ (O.ordinary i).domain
      rw [O.domain_eq i]
      refine ⟨inside, ?_⟩
      change (D.geometry i).commonStart - 1 < z.re
      rw [D.geometry_start i]
      exact (by
        change (S.family.test i.2).workingAnchor + i.1.val ≤ z.re at front
        linarith [W.backstep_positive])
  refine ⟨D.baseShift, D.baseShift_nonnegative, D.backstep, Tf, hthreshold, ?_⟩
  rw [ht]
  exact ⟨fun _ => rfl, hO'v, fun _ => rfl, D.geometry_start, hrooms, hlog, hcx,
    fun x j => by rw [D.geometry_epsilon x]; exact D.epsilon_half j,
    fun x sign j hj => ⟨by rw [D.geometry_epsilon x]; exact D.epsilon_retained x.2 j hj,
      fun u hu _ => D.geometry_good x sign j (D.epsilon_retained x.2 j hj) u (by
        rwa [(D.geometry x).common_start sign j] at hu),
      fun z hz _ => D.geometry_collar x sign j (D.epsilon_retained x.2 j hj) z hz⟩,
    fun x j u hu => by
      have := hold x.2
      have := hslack x
      rw [D.geometry_start x] at hu
      exact S.rate x.2 j u (by linarith),
    hcontrols, hphase, hfamily, fun x sign j z hz => (D.geometry_rooms x sign j z hz).1⟩

end Hilbert16.TerminalAtlas.InitialChartData

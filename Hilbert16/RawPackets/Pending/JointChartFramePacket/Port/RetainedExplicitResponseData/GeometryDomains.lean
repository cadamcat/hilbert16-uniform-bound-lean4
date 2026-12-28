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
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Regime
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ChartHorizontalPhase
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.ControlledFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.OrdinaryTests
/-! # Retained angular domains for the continued controlled family -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets.FramePathSupply Hilbert16.FlagContours
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

open private chartPathControlFrom_of_same from
  Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

/-- The continued family retains inclusion in the original member rooms.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem retainedGeometry_with_domains (X : FrameDispersal E)
    {V : PacketAvailability X.core X.plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V 2 R)
    (hmem : ∀ q, SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧
      ChartTestRooms E (S.family.test q))
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test)
    (D : ContinueAllShiftsGeometryData X S R')
    (ordinaryTaylor : OrdinaryDerivativeTaylor
      (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => (S.family.test x.2).ordinary)
      (fun x sign j => ((D.geometry x).room sign j).domain) (X.plan R').working.taylorOrder) :
    ∃ baseShift : ℝ, 0 ≤ baseShift ∧
      (X.plan R').working.backstep ≤ R.backstep + baseShift ∧
      ∃ Tf : ControlledPacketTests F b (X.plan R').working
          ({shift : ℝ // baseShift ≤ shift} × ℕ),
        Tf.threshold.comparisons = S.family.threshold.comparisons ++
          [(RateExpression.sinceAnchor, (0 : ℝ))] ∧
        (∀ x, (Tf.test x).path = (S.family.test x.2).path) ∧
        (∀ x, (Tf.test x).ordinary.value = (S.family.test x.2).ordinary.value) ∧
        (∀ x, (Tf.test x).workingAnchor = (S.family.test x.2).workingAnchor + x.1.val) ∧
        (∀ x, (Tf.test x).geometry.commonStart =
          (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep) ∧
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
  obtain ⟨Q⟩ := exists_retainedOrdinaryTests X S R' D
  -- `D.far` forces the later floor at least three units past the old anchor backstep.
  have hslack (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) :
      (S.family.test x.2).workingAnchor - R.backstep ≤
        (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 := by
    by_contra h
    exact lt_irrefl _ ((D.far x ((S.family.test x.2).workingAnchor - R.backstep)
      (lt_of_not_ge h)).1)
  have hold (q : ℕ) : (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor - R.backstep :=
    le_of_eq (S.family.test q).geometry_backstep
  let t' := retainedContinuedTest X S R' D Q hval hkeep
  have hO'v : ∀ x, (t' x).ordinary.value = (S.family.test x.2).ordinary.value := Q.value
  let Tf := retainedControlledFamily X S R' D Q hval hkeep ordinaryTaylor
  have hgeom (x) : (t' x).geometry = D.geometry x := rfl
  have hgeomTf (x) : (Tf.test x).geometry = D.geometry x := rfl
  have hlow : ∀ x sign (j : Fin m), j.val = 0 → ∀ u, (D.geometry x).commonStart < u →
      -(1 / (t' x).path.rate j u) ≤ ((D.geometry x).room sign j).lower u := by
    intro x sign j hj u hu
    rcases (hmem x.2).2 with ⟨-, -, -, hlow0⟩
    have hold' : ((S.family.test x.2).geometry.room sign j).start < u := by
      rw [(S.family.test x.2).geometry.common_start sign j]
      have := hold x.2
      have := hslack x
      rw [D.geometry_start x] at hu
      linarith
    exact (hlow0 sign j hj u hold').trans (D.geometry_cut x sign j u hu).2.2
  have hrooms : ∀ x, ChartTestRooms E (t' x) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      rw [hgeom x, D.geometry_determination x sign j, hO'v x]
      rfl
    · intro sign j u hu
      rw [hgeom x, (D.geometry x).common_start sign j] at hu
      have h := D.geometry_cut x sign j u hu
      change ((D.geometry x).room sign j).upper u ≤
          ((D.geometry x).room sign j).side u + 2 * ((D.geometry x).room sign j).sideWidth u ∧
        ((D.geometry x).room sign j).sideWidth u ≤
          2 / ((D.geometry x).constant * (S.family.test x.2).path.rate j u *
            (1 + (S.family.test x.2).path.referenceLog j u) ^ (D.geometry x).bufferPower)
      rw [D.geometry_constant x, D.geometry_buffer x]
      exact ⟨h.1, h.2.1⟩
    · rw [hgeom x, D.geometry_sidePower x, D.geometry_buffer x]
      have h4 := (S.family.test x.2).geometry.sidePower_upper
      have h8 : (8 : ℝ) ≤ (D.bufferPower : ℝ) := by exact_mod_cast D.buffer_large
      linarith
    · intro sign j hj u hu
      rw [hgeom x, (D.geometry x).common_start sign j] at hu
      exact hlow x sign j hj u hu
  have hlog : ∀ x sign j z, z ∈ ((t' x).geometry.room sign j).domain →
      ChartLogRegion (t' x).path j z := by
    intro x sign j z hz
    refine chartRooms_logRegion_of (D.geometry x) (D.geometry_determination x) (hlow x)
      (D.geometry x).commonStart ?_ sign j z hz ?_
    · intro u hu
      refine ⟨⟨?_, fun i => ?_⟩, hu⟩
      · rw [D.geometry_error x]
        have hfu := D.far x u (by rw [D.geometry_start x] at hu; linarith)
        exact lt_of_le_of_lt (D.geometryError_small u (by linarith)) (by norm_num)
      · have hR := D.regime x u (by rw [D.geometry_start x] at hu; linarith)
        have h1 := hR.rate_lower i
        have h2 := hR.f_ge i
        linarith
    · have h : ((D.geometry x).room sign j).start < z.re := hz.1
      rwa [(D.geometry x).common_start sign j] at h
  have hcx : ∀ x, ∃ Cx : ChartPathContext E (t' x).path (t' x).ordinary.value,
      ∀ sign j, (t' x).geometry.determination sign j =
        chartDetermination E (t' x).path (t' x).ordinary.value Cx.region
          Cx.region_open Cx.analytic := by
    intro x
    obtain ⟨Cx', hregion⟩ := ChartPathContext.congr (hO'v x).symm (D.controls x.2).context
    refine ⟨Cx', fun sign j => ?_⟩
    rw [hgeom x, D.geometry_determination x sign j]
    exact chartDetermination_congr E _ (hO'v x).symm hregion.symm _ _ _ _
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
    · change (D.geometry (shift, q)).commonStart ≤
        max (max (S.family.test q).path.start
          ((S.family.test q).workingAnchor + ↑shift -
            (X.plan R').working.backstep)) 0
      rw [D.geometry_start (shift, q)]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · change (S.family.test q).path.start ≤
        max ((S.family.test q).workingAnchor + ↑shift -
          (X.plan R').working.backstep) 0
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
          change (S.family.test i.2).workingAnchor + i.1.val + M' ≤ S₀ at hS₀
          have hsh : 0 ≤ i.1.val := le_trans D.baseShift_nonnegative i.1.property
          linarith))
    · intro i
      change _ ≤ (S.family.test i.2).workingAnchor + i.1.val
      linarith [i.1.property, D.baseShift_nonnegative]
    · intro i z front inside
      change z ∈ (Q.ordinary i).domain
      rw [Q.domain i]
      refine ⟨inside, ?_⟩
      change (D.geometry i).commonStart - 1 < z.re
      rw [D.geometry_start i]
      exact (by
        change (S.family.test i.2).workingAnchor + i.1.val ≤ z.re at front
        linarith [(X.plan R').working.backstep_positive])
  refine ⟨D.baseShift, D.baseShift_nonnegative, D.backstep, Tf, rfl, fun _ => rfl, hO'v,
    fun _ => rfl, D.geometry_start, hrooms, hlog, hcx,
    fun x j => by rw [hgeomTf x, D.geometry_epsilon x]; exact D.epsilon_half j,
    fun x sign j hj => ⟨by rw [hgeomTf x, D.geometry_epsilon x]; exact D.epsilon_retained x.2 j hj,
      fun u hu _ => D.geometry_good x sign j (D.epsilon_retained x.2 j hj) u (by
        rwa [hgeomTf x, (D.geometry x).common_start sign j] at hu),
      fun z hz _ => D.geometry_collar x sign j (D.epsilon_retained x.2 j hj) z hz⟩,
    fun x j u hu => by
      have := hold x.2
      have := hslack x
      rw [hgeomTf x, D.geometry_start x] at hu
      exact S.rate x.2 j u (by linarith),
    hcontrols, hphase, hfamily,
    fun x sign j z hz => (D.geometry_rooms x sign j z hz).1⟩

end Hilbert16.RawPackets.FrameDispersal

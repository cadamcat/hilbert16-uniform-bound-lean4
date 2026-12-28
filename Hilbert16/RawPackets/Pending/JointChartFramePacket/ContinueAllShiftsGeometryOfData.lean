import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ChartHorizontalPhase
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.JetAgree
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.OrdinaryRaise
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.IndexedControlledFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets.FramePathSupply Hilbert16.FlagContours
open scoped Topology

open private chartPathControlFrom_of_same from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
open private ordinary_return_into_open from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/- Proof sketch. At each indexed geometry raise the original ordinary test,
then pack the continued tests using exists_indexedControlledFamily and the
chosen common background/jet/geometry bounds. Retain the exact room/context,
log and collar statements. Slice controls, phase and rate copy the old proof;
all-order starts transfer along the retained path and ordinary functions.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
/-- Chosen common geometry data yield the controlled family at all later shifts.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
theorem exists_continueAllShifts_geometryOfData (X : FrameDispersal E)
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
        ChartFamilyStarts E Tf.test := by
  classical
  -- `D.far` forces the later floor at least three units past the old anchor backstep.
  have hslack (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) :
      (S.family.test x.2).workingAnchor - R.backstep ≤
        (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 := by
    by_contra h
    exact lt_irrefl _ ((D.far x ((S.family.test x.2).workingAnchor - R.backstep)
      (lt_of_not_ge h)).1)
  have hold (q : ℕ) : (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor - R.backstep :=
    (S.family.test q).geometry_backstep.le
  -- Positive jets of the original ordinary test, read past the moved floor minus one.
  have hjet : ∀ x j (r : ℕ), 0 < r → r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (D.geometry x).commonStart - 1 < u →
      ‖realJet r (fun v => ((S.family.test x.2).ordinary.real_reference v j : ℂ)) u‖ ≤
        D.jetModulus.value u := by
    intro x j r hr hrN u hu
    have hu' : (S.family.test x.2).workingAnchor + x.1.val -
        (X.plan R').working.backstep - 3 < u := by
      rw [D.geometry_start x] at hu
      linarith
    obtain ⟨hu1, -, hu3⟩ := D.far x u hu'
    have hO0s : (S.family.test x.2).ordinary.start < u := by
      have := (S.family.test x.2).backstep_room
      linarith
    have hO1s : (D.controls x.2).ordinary.start < u := by
      have := (D.controls x.2).ordinary_start_upper
      linarith
    rw [OrdinaryTest.realJet_eq_of_value_eq (S.family.test x.2).ordinary
      (D.controls x.2).ordinary (D.controls x.2).ordinary_value u hO0s hO1s j r]
    exact (D.controls x.2).ordinary_jets j r hr (hrN.trans (Nat.le_add_right _ _)) u
      ((D.controls x.2).ordinary.forward_domain (u : ℂ) (by simpa using hO1s)
        (by simpa using (D.controls x.2).ordinary.halfWidth_positive))
  have hraise := fun x => OrdinaryTest.exists_raise (S.family.test x.2).ordinary
    (X.plan R').working.jetOrder ((D.geometry x).commonStart - 1)
    (by
      have := (S.family.test x.2).backstep_room
      rw [D.geometry_start x]
      linarith [hslack x])
    D.jetModulus (hjet x)
  choose O' hO'd hO'v hO's hO'h hO'r using hraise
  -- Same path, same ordinary value, the supplied geometry, anchor moved by the shift.
  let t' : {shift : ℝ // D.baseShift ≤ shift} × ℕ →
      PacketTest F n b (X.plan R').working := fun x =>
    { path := (S.family.test x.2).path
      ordinary := O' x
      workingAnchor := (S.family.test x.2).workingAnchor + x.1.val
      working_anchor_after_tuning := by
        have := (S.family.test x.2).working_anchor_after_tuning
        linarith [x.1.property, D.baseShift_nonnegative]
      geometry := D.geometry x
      geometry_order := by rw [D.geometry_order x]
      side_weight_guard := by rw [D.geometry_weight x]; exact D.sideWeight_request
      join_epsilon_guard := fun j => by rw [D.geometry_epsilon x]; exact D.epsilon_request j
      full_ordinary_range := fun sign j z hz _ => by
        have hz0 := (D.geometry_rooms x sign j z hz).1
        have hre : (D.geometry x).commonStart < z.re := by
          have h := hz.1
          rwa [(D.geometry x).common_start sign j] at h
        refine ⟨?_, ?_⟩
        · rw [hO'd x]
          exact ⟨((S.family.test x.2).room_ordinary_range hz0).1,
            show _ < z.re by linarith⟩
        · rw [hO'v x, hkeep]
          exact hval x.2 sign j z hz0
      backstep_room := by
        rw [hO's x, D.geometry_start x]
        linarith
      path_backstep := by
        have hp := (D.geometry x).path_start
        rw [D.geometry_start x] at hp
        linarith
      geometry_backstep := by
        change (D.geometry x).commonStart = _
        exact D.geometry_start x }
  let Tn : RateThreshold m :=
    ⟨S.family.threshold.comparisons ++ [(RateExpression.sinceAnchor, (0 : ℝ))]⟩
  have hTn_mem : ∀ e ∈ Tn.comparisons,
      e ∈ S.family.threshold.comparisons ∨ e = (RateExpression.sinceAnchor, (0 : ℝ)) := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)
  have hTn_log : ∀ j : Fin m, ∃ e ∈ Tn.comparisons, e.1 = .logarithm j := fun j => by
    obtain ⟨e, he, h⟩ := S.family.logarithm_comparisons j
    exact ⟨e, List.mem_append_left _ he, h⟩
  have hTn_speed : ∀ j : Fin m, ∃ e ∈ Tn.comparisons, e.1 = .speed j := fun j => by
    obtain ⟨e, he, h⟩ := S.family.speed_comparisons j
    exact ⟨e, List.mem_append_left _ he, h⟩
  have hTn_gap : ∀ i j : Fin m, i < j → ∃ e ∈ Tn.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)) := fun i j hij => by
    obtain ⟨e, he, h⟩ := S.family.gap_comparisons i j hij
    exact ⟨e, List.mem_append_left _ he, h⟩
  have hTn_sgap : ∀ i j : Fin m, i < j → ∃ e ∈ Tn.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j)) := fun i j hij => by
    obtain ⟨e, he, h⟩ := S.family.speed_gap_comparisons i j hij
    exact ⟨e, List.mem_append_left _ he, h⟩
  have hTn_div : ∀ x, ∀ e ∈ Tn.comparisons,
      Tendsto (e.1.eval (t' x).path) atTop atTop := fun x e he => by
    rcases hTn_mem e he with h | rfl
    · exact S.family.comparisons_diverge x.2 e h
    · change Tendsto (fun u => u - (S.family.test x.2).path.anchor) atTop atTop
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-(S.family.test x.2).path.anchor) tendsto_id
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
      rw [D.geometry_determination x sign j, hO'v x]
      rfl
    · intro sign j u hu
      rw [(D.geometry x).common_start sign j] at hu
      have h := D.geometry_cut x sign j u hu
      change ((D.geometry x).room sign j).upper u ≤
          ((D.geometry x).room sign j).side u + 2 * ((D.geometry x).room sign j).sideWidth u ∧
        ((D.geometry x).room sign j).sideWidth u ≤
          2 / ((D.geometry x).constant * (S.family.test x.2).path.rate j u *
            (1 + (S.family.test x.2).path.referenceLog j u) ^ (D.geometry x).bufferPower)
      rw [D.geometry_constant x, D.geometry_buffer x]
      exact ⟨h.1, h.2.1⟩
    · rw [D.geometry_sidePower x, D.geometry_buffer x]
      have h4 := (S.family.test x.2).geometry.sidePower_upper
      have h8 : (8 : ℝ) ≤ (D.bufferPower : ℝ) := by exact_mod_cast D.buffer_large
      linarith
    · intro sign j hj u hu
      rw [(D.geometry x).common_start sign j] at hu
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
    · have h := hz.1
      rwa [(D.geometry x).common_start sign j] at h
  have hcx : ∀ x, ∃ Cx : ChartPathContext E (t' x).path (t' x).ordinary.value,
      ∀ sign j, (t' x).geometry.determination sign j =
        chartDetermination E (t' x).path (t' x).ordinary.value Cx.region
          Cx.region_open Cx.analytic := by
    intro x
    obtain ⟨Cx', hregion⟩ := ChartPathContext.congr (hO'v x).symm (D.controls x.2).context
    refine ⟨Cx', fun sign j => ?_⟩
    rw [D.geometry_determination x sign j]
    exact chartDetermination_congr E _ (hO'v x).symm hregion.symm _ _ _ _
  have hMo : ∀ x j (r : ℕ), r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (t' x).ordinary.domain →
      ‖realJet r (fun v => ((t' x).ordinary.real_reference v j : ℂ)) u‖ ≤
        max S.family.commonBound 1 := by
    intro x j r hr u hu
    rw [hO'r x]
    rw [hO'd x] at hu
    obtain ⟨hu1, hu2⟩ := hu
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact (S.family.ordinary_jet_bound x.2 j 0 (Nat.zero_le _) u hu1 (by
        have hu' : (D.geometry x).commonStart - 1 < u := by simpa using hu2
        rw [D.geometry_start x] at hu'
        linarith [hslack x])).trans (le_max_left _ _)
    · exact (hjet x j r hr0 hr u (by simpa using hu2)).trans
        ((D.jetModulus_small u (by
          have hu' : (D.geometry x).commonStart - 1 < u := by simpa using hu2
          have hfu := D.far x u (by rw [D.geometry_start x] at hu'; linarith)
          linarith)).trans (le_max_right _ _))
  have hμ : ∀ x j (r : ℕ), 0 < r → r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (t' x).ordinary.domain →
      ‖realJet r (fun v => ((t' x).ordinary.real_reference v j : ℂ)) u‖ ≤
        D.jetModulus.value u := by
    intro x j r hr0 hr u hu
    rw [hO'r x]
    rw [hO'd x] at hu
    exact hjet x j r hr0 hr u (by simpa using hu.2)
  have hlowc : ∀ (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) (j l : Fin m),
      ∃ c' : ControlledBackground (X.plan R').working.taylorOrder,
        c'.domain = ((D.controls x.2).background j l).domain ∩ {z : ℂ | |z.im| < 1} ∧
          c'.value = ((D.controls x.2).background j l).value ∧
          c'.reference = ((D.controls x.2).background j l).reference ∧
          c'.constant = ((D.order : ℝ) + 2) * ((D.controls x.2).background j l).constant *
            (1 + 1) ^ (D.order + 1) :=
    fun x j l => ControlledBackground.exists_lowerOrder ((D.controls x.2).background j l)
      (X.plan R').working.taylorOrder (by have hord := D.order_large; omega) 1 one_pos
  choose cl hcld hclv hclr hclc using hlowc
  let Mo : ℝ := max S.family.commonBound 1
  let Mc : ℝ := ((D.order : ℝ) + 2) * D.constant * (1 + 1) ^ (D.order + 1)
  let Mg : ℝ := D.geometryConstant
  let common : ℝ := 1 + |Mo| + |Mc| + |Mg|
  have hcommon : 0 < common := by
    dsimp [common]; positivity
  have hMo_common : Mo ≤ common := by
    dsimp [common]; linarith [le_abs_self Mo, abs_nonneg Mc, abs_nonneg Mg]
  have hMc_common : Mc ≤ common := by
    dsimp [common]; linarith [le_abs_self Mc, abs_nonneg Mo, abs_nonneg Mg]
  have hMg_common : Mg ≤ common := by
    dsimp [common]; linarith [le_abs_self Mg, abs_nonneg Mo, abs_nonneg Mc]
  have hMc_le : ∀ x (sign : Bool) (j l : Fin m), (cl x j l).constant ≤ Mc := by
    intro x _ j l
    rw [hclc x j l]
    have hc := (D.controls x.2).background_bound j l
    have h2 : (0 : ℝ) ≤ (1 + 1) ^ (D.order + 1) := by positivity
    have hJ0 : (0 : ℝ) ≤ (D.order : ℝ) + 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hJ0) h2
  have hcdom : ∀ x sign j l, ((t' x).geometry.room sign j).domain ⊆ (cl x j l).domain := by
    intro x sign j l z hz
    rw [hcld x j l]
    exact ⟨(D.controls x.2).background_domain j l (D.geometry_rooms x sign j z hz).2.1,
      show |z.im| < 1 from (D.geometry_rooms x sign j z hz).2.2.1⟩
  have hcval : ∀ x sign j l, Set.EqOn (cl x j l).value
      (fun z => ((t' x).geometry.determination sign j).background z l)
      ((t' x).geometry.room sign j).domain := by
    intro x sign j l z hz
    rw [hclv x j l, (D.controls x.2).background_value j l
      (D.geometry_rooms x sign j z hz).2.1, D.geometry_determination x sign j]
    rfl
  have hcref : ∀ x (sign : Bool) j l u,
      (cl x j l).reference u = ((t' x).path.referenceBackground u l : ℂ) := by
    intro x _ j l u
    rw [hclr x j l]
    exact (D.controls x.2).background_reference j l u
  have hstrip : ∀ x (z : ℂ), (t' x).geometry.commonStart < z.re →
      |z.im| < (t' x).ordinary.halfWidth → z ∈ (t' x).ordinary.domain := by
    intro x z hz hw
    rw [hO'h x] at hw
    rw [hO'd x]
    refine ⟨S.family.ordinary_forward_strip x.2 z ?_ ?_ hw, ?_⟩
    · rw [D.geometry_start x] at hz
      linarith [hold x.2, hslack x, hz]
    · change (D.geometry x).commonStart < z.re at hz
      rw [D.geometry_start x] at hz
      linarith [hslack x, hz]
    · change (D.geometry x).commonStart < z.re at hz
      show (D.geometry x).commonStart - 1 < z.re
      linarith
  have hwidth : ∀ x sign j z, z ∈ ((t' x).geometry.room sign j).domain →
      |z.im| < (t' x).ordinary.halfWidth := by
    intro x sign j z hz
    rw [hO'h x]
    exact S.family.ordinary_room_width x.2 sign j z (D.geometry_rooms x sign j z hz).1
  have hsf : ∀ x sign (j : Fin m), 0 < j.val →
      (t' x).path.anchor - ((X.plan R').working.backstep + 2) ≤
        ((t' x).geometry.room sign j).start := by
    intro x sign j _
    rw [(D.geometry x).common_start sign j, D.geometry_start x]
    have := (S.family.test x.2).working_anchor_after_tuning
    linarith [x.1.property, D.baseShift_nonnegative]
  have hder_growth : ∀ x (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((t' x).geometry.room sign j).domain → Tn.Ready (t' x).path z.re →
      ‖deriv (t' x).ordinary.value z‖ ≤ D.constant := by
    intro x sign j z hz _
    rw [hO'v x]
    exact (D.controls x.2).derivative j z (D.geometry_rooms x sign j z hz).2.1
  have hder_drift : ∀ x (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((t' x).geometry.room sign j).domain → |z.im| ≤ 1 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I) ∈ (t' x).ordinary.domain ∧
          ‖deriv (t' x).ordinary.value
            ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ D.constant := by
    intro x sign j z hz _ r hr
    have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
    have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
    have hle : |r * z.im| ≤ |z.im| := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    have hrange := (D.geometry_rooms x sign j z hz).2.1
    rw [angularRange, Set.mem_ofPred_eq] at hrange
    obtain ⟨hzr1, hzr2⟩ := hrange
    refine ⟨(O' x).forward_domain _ ?_ ?_, ?_⟩
    · rw [hre, hO's x]
      have h := hz.1
      rw [(D.geometry x).common_start sign j] at h
      linarith
    · rw [him, hO'h x]
      exact lt_of_le_of_lt hle
        (S.family.ordinary_room_width x.2 sign j z (D.geometry_rooms x sign j z hz).1)
    · rw [hO'v x]
      refine (D.controls x.2).derivative j _ ?_
      simp only [angularRange, Set.mem_ofPred_eq, hre, him]
      exact ⟨hzr1, lt_of_le_of_lt hle hzr2⟩
  let Tf : ControlledPacketTests F b (X.plan R').working
      ({shift : ℝ // D.baseShift ≤ shift} × ℕ) :=
    { test := t'
      ordinary_forward_strip := fun x z hz _ hw => hstrip x z hz hw
      ordinary_room_width := hwidth
      startFloor := (X.plan R').working.backstep + 2
      start_floor := hsf
      anchorFloor := S.family.anchorFloor
      anchor_floor := fun x => S.family.anchor_floor x.2
      polylogBound := D.power
      polylog_bound := fun x => le_of_eq (D.geometry_power x)
      bufferBound := D.bufferPower
      buffer_bound := fun x => le_of_eq (D.geometry_buffer x)
      free_rules := fun x => S.family.free_rules x.2
      cap_control := S.family.cap_control.reindex (fun x => x.2) (fun _ => rfl) (fun x => by
        change (S.family.test x.2).workingAnchor - R.backstep ≤
          (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep
        linarith only [hslack x])
      commonBound := common
      commonBound_positive := hcommon
      smallJets := fun _ => D.jetModulus
      threshold := Tn
      logarithm_comparisons := hTn_log
      speed_comparisons := hTn_speed
      gap_comparisons := hTn_gap
      speed_gap_comparisons := hTn_sgap
      comparisons_diverge := hTn_div
      ordinary_jet_bound := fun x j a ha u hu _ => (hMo x j a ha u hu).trans hMo_common
      positive_jet_small := fun _ x j a ha hM u hu _ _ => hμ x j a ha hM u hu
      backgroundControl := fun x _ j l => cl x j l
      background_domain := fun x sign j l _ hz => hcdom x sign j l hz.1
      background_value := hcval
      background_reference := hcref
      background_bound := fun x sign j l => (hMc_le x sign j l).trans hMc_common
      geometry_bound := fun x => (le_of_eq (D.geometry_constant x)).trans hMg_common
      geometry_error := D.geometryError
      geometry_error_bound := fun x u _ => le_of_eq (congr_fun (congr_arg VanishingModulus.value
        (D.geometry_error x)) u)
      individual_return := fun W' hW' hb x =>
        ordinary_return_into_open (t' x).ordinary W' hW' hb
      ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound t' Tn D.bufferPower
        (fun x => le_of_eq (D.geometry_buffer x)) D.constant
        (fun x sign j z hz _ hr => hder_growth x sign j z hz hr)
      ordinary_room_drift := OrdinaryRoomDrift.of_vertical_deriv t' D.constant
        (fun x sign j z hz _ him r hr => hder_drift x sign j z hz him r hr)
      ordinary_derivative_taylor := ordinaryTaylor.restrict id hO'v hO'r (fun _ _ _ => Subset.rfl) le_rfl }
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
          have hsh : 0 ≤ i.1.val := le_trans D.baseShift_nonnegative i.1.property
          linarith))
    · intro i
      change _ ≤ (S.family.test i.2).workingAnchor + i.1.val
      linarith [i.1.property, D.baseShift_nonnegative]
    · intro i z front inside
      change z ∈ (O' i).domain
      rw [hO'd i]
      refine ⟨inside, ?_⟩
      change (D.geometry i).commonStart - 1 < z.re
      rw [D.geometry_start i]
      exact (by
        change (S.family.test i.2).workingAnchor + i.1.val ≤ z.re at front
        linarith [(X.plan R').working.backstep_positive])
  refine ⟨D.baseShift, D.baseShift_nonnegative, D.backstep, Tf, rfl, fun _ => rfl, hO'v,
    fun _ => rfl, D.geometry_start, hrooms, hlog, hcx,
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
    hcontrols, hphase, hfamily⟩

end Hilbert16.RawPackets.FrameDispersal

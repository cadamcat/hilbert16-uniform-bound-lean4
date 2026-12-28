import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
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
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonOrdinaryContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonTestGeometry
/-! # A controlled family over all sufficiently large common shifts -/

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

open private ordinary_return_into_open
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily

/-- The retained paths and ordinary functions form one controlled family
indexed by all common shifts beyond the geometric floor. -/
theorem commonContinuationControlled_exists (D : CommonContinuationGeometry E S W)
    (O : CommonContinuationOrdinary D)
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger)
    (hrooms0 : ∀ q, ChartTestRooms E (S.family.test q))
    (ordinaryTaylor : OrdinaryDerivativeTaylor
      (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => (S.family.test x.2).ordinary)
      (fun x sign j => ((D.geometry x).room sign j).domain) W.taylorOrder) :
    ∃ Tf : ControlledPacketTests F b W ({shift : ℝ // D.baseShift ≤ shift} × ℕ),
      Tf.test = commonContinuationTest D O hval ∧
      Tf.threshold.comparisons = S.family.threshold.comparisons ++
        [(RateExpression.sinceAnchor, (0 : ℝ))] := by
  classical
  let t' := commonContinuationTest D O hval
  have hold := commonGeometry_oldStart S
  have hslack := commonGeometry_slack D
  let O' := O.ordinary
  have hO'd := O.domain_eq
  have hO'v := O.value_eq
  have hO's := O.start_eq
  have hO'h := O.width_eq
  have hMo := O.jet_bound
  have hμ := O.jet_small
  obtain ⟨-, -, -, hstrip, hwidth⟩ := commonContinuationTest_properties D O hval hrooms0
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
  have hlowc : ∀ (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) (j l : Fin m),
      ∃ c' : ControlledBackground W.taylorOrder,
        c'.domain = ((D.controls x.2).background j l).domain ∩ {z : ℂ | |z.im| < 1} ∧
          c'.value = ((D.controls x.2).background j l).value ∧
          c'.reference = ((D.controls x.2).background j l).reference ∧
          c'.constant = ((D.order : ℝ) + 2) * ((D.controls x.2).background j l).constant *
            (1 + 1) ^ (D.order + 1) :=
    fun x j l => ControlledBackground.exists_lowerOrder ((D.controls x.2).background j l)
      W.taylorOrder (by have hord := D.order_large; omega) 1 one_pos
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
  have hsf : ∀ x sign (j : Fin m), 0 < j.val →
      (t' x).path.anchor - (W.backstep + 2) ≤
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
  let Tf : ControlledPacketTests F b W
      ({shift : ℝ // D.baseShift ≤ shift} × ℕ) :=
    { test := t'
      ordinary_forward_strip := fun x z hz _ hw => hstrip x z hz hw
      ordinary_room_width := hwidth
      startFloor := W.backstep + 2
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
          (S.family.test x.2).workingAnchor + x.1.val - W.backstep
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
      ordinary_derivative_taylor := ordinaryTaylor.restrict id O.value_eq O.reference_eq
        (fun _ _ _ => Set.Subset.rfl) le_rfl }
  exact ⟨Tf, rfl, rfl⟩

end Hilbert16.TerminalAtlas.InitialChartData

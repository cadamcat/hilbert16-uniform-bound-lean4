import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.OrdinaryTests
/-! # A controlled family on the retained continued tests -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets.FramePathSupply Hilbert16.FlagContours
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

open private ordinary_return_into_open from
  Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.ControlledFamily

/-- Keep the chosen member tests while assembling their common finite controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def retainedControlledFamily
    (X : FrameDispersal E) {V : PacketAvailability X.core X.plan}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (D : ContinueAllShiftsGeometryData X S R')
    (Q : RetainedOrdinaryTests X S R' D)
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary)
    (ordinaryTaylor : OrdinaryDerivativeTaylor
      (fun x : {shift : ℝ // D.baseShift ≤ shift} × ℕ => (S.family.test x.2).ordinary)
      (fun x sign j => ((D.geometry x).room sign j).domain) (X.plan R').working.taylorOrder) :
    ControlledPacketTests F b (X.plan R').working
      ({shift : ℝ // D.baseShift ≤ shift} × ℕ) := by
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
  let t' := retainedContinuedTest X S R' D Q hval hkeep
  have hO'd : ∀ x, (t' x).ordinary.domain = (S.family.test x.2).ordinary.domain ∩
      {z : ℂ | (D.geometry x).commonStart - 1 < z.re} := Q.domain
  have hO'v : ∀ x, (t' x).ordinary.value = (S.family.test x.2).ordinary.value := Q.value
  have hO's : ∀ x, (t' x).ordinary.start = (D.geometry x).commonStart - 1 := Q.start
  have hO'h : ∀ x, (t' x).ordinary.halfWidth = (S.family.test x.2).ordinary.halfWidth := Q.halfWidth
  have hO'r : ∀ x, (t' x).ordinary.real_reference =
      (S.family.test x.2).ordinary.real_reference := Q.reference
  have hjet := Q.jets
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
      (D.geometry_rooms x sign j z hz).2.1]
    change _ = ((D.geometry x).determination sign j).background z l
    rw [D.geometry_determination x sign j]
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
    · change (D.geometry x).commonStart < z.re at hz
      rw [D.geometry_start x] at hz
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
    change (S.family.test x.2).path.anchor - ((X.plan R').working.backstep + 2) ≤
      ((D.geometry x).room sign j).start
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
    refine ⟨(t' x).ordinary.forward_domain _ ?_ ?_, ?_⟩
    · rw [hre, hO's x]
      have h : ((D.geometry x).room sign j).start < z.re := hz.1
      rw [(D.geometry x).common_start sign j] at h
      linarith
    · rw [him, hO'h x]
      exact lt_of_le_of_lt hle
        (S.family.ordinary_room_width x.2 sign j z (D.geometry_rooms x sign j z hz).1)
    · rw [hO'v x]
      refine (D.controls x.2).derivative j _ ?_
      simp only [angularRange, Set.mem_ofPred_eq, hre, him]
      exact ⟨hzr1, lt_of_le_of_lt hle hzr2⟩
  exact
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
      ordinary_derivative_taylor := ordinaryTaylor.restrict id Q.value Q.reference
        (fun _ _ _ => Subset.rfl) le_rfl }

end Hilbert16.RawPackets.FrameDispersal

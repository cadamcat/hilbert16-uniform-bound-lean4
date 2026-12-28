import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredMovedColumns
import Hilbert16.CleanRoom.Calculus.AngularMeasuredPrecedingUpgrade
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberWeightedPrecision
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalRatioRecordClock
import Hilbert16.CleanRoom.Calculus.TerminalShiftedUpgradeClock
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SourceEnvelopePackage
/-! # The measured upgrade on shifted columns

Moving a working anchor preserves the exact source values and
mechanisms, so the two measured floor bounds pass to the shifted
family and the upgrade returns at the same precision.
Source: 03-separation.tex:91–112,799–817,959–1053,1380–1392.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R R' : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation C (A'.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell} {G' : CoupledFamily A' E' p ell}

/-- The measured floor for bounded-slope critical sources survives a source copy. -/
theorem CopiedSourceMeasures.boundedFloor (copy : CopiedSourceMeasures G G')
    {r : ℝ} (paid : BoundedCriticalSourceFloor G r) : BoundedCriticalSourceFloor G' r := by
  intro i sign q z active critical
  obtain ⟨index, info⟩ := copy i sign
  obtain ⟨_, value, _, precision, lower, read⟩ := info q
  rw [value] at active
  rw [precision, lower]
  apply paid i sign (index q) z active
  exact (read (fun {_} mechanism => BoundedCriticalMechanism p mechanism)).mp critical

/-- The rectangle's critical case uses only the mechanism and reference
logarithms at the source point. -/
theorem CopiedSourceMeasures.rectangleFloor (copy : CopiedSourceMeasures G G')
    (paths : ∀ i, (A'.test i).path = (A.test i).path) {r : ℝ}
    (paid : ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G hp i sign q z →
      r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower) :
    ∀ i sign (hp : 0 < p.val) q z, ((G'.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G' hp i sign q z →
      r ≤ ((G'.packet i sign).source q).precision * ((G'.packet i sign).source q).costLower := by
  intro i sign hp q z active critical
  obtain ⟨index, info⟩ := copy i sign
  obtain ⟨_, value, _, precision, lower, read⟩ := info q
  have onNew : CriticalRectangleMechanism p hp (A'.test i).path z ((G'.packet i sign).source q).mechanism :=
    critical
  rw [paths i] at onNew
  rw [value] at active
  rw [precision, lower]
  apply paid i sign hp (index q) z active
  exact (read (fun {_} mechanism => CriticalRectangleMechanism p hp (A.test i).path z mechanism)).mp onNew

/-- Copying the gluing mechanism and its two measured factors preserves the floor. -/
theorem CopiedSourceMeasures.joinFloor (copy : CopiedSourceMeasures G G')
    {r : ℝ} (paid : JoinSourceFloor G r) : JoinSourceFloor G' r := by
  intro i sign q z active j hj
  obtain ⟨index, info⟩ := copy i sign
  obtain ⟨_, value, _, precision, lower, read⟩ := info q
  rw [value] at active
  rw [precision, lower]
  apply paid i sign (index q) z active j
  exact (read (fun {_} mechanism => mechanism.joinIndex = some j)).mp hj

/-- The selected preceding-join floor follows the copied physical source. -/
theorem CopiedSourceMeasures.precedingFloor (copy : CopiedSourceMeasures G G')
    {r : ℝ} (paid : PrecedingJoinSourceFloor G r) : PrecedingJoinSourceFloor G' r := by
  intro i sign hp q z active hj
  obtain ⟨index, info⟩ := copy i sign
  obtain ⟨_, value, _, precision, lower, read⟩ := info q
  rw [value] at active
  rw [precision, lower]
  apply paid i sign hp (index q) z active
  exact (read (fun {_} mechanism => mechanism.joinIndex = some (previousLevel p hp))).mp hj

/-- The rate and gain of an older copied gluing source agree. -/
theorem CopiedSourceMeasures.joinFloorWithGain (copy : CopiedSourceMeasures G G')
    {r older : ℝ} (paid : JoinSourceFloorWithGain G r older) : JoinSourceFloorWithGain G' r older := by
  intro i sign hp q z active j earlier hj
  obtain ⟨index, info⟩ := copy i sign
  obtain ⟨_, value, _, precision, lower, read⟩ := info q
  rw [value] at active
  rw [precision, lower]
  apply paid i sign hp (index q) z active j earlier
  exact (read (fun {_} mechanism => mechanism.joinIndex = some j)).mp hj

/-- Shifting the left column preserves the measured gluing floor and
the upgrade's numerical rate. -/
theorem precedingUpgrade_of_measured_shift_window_clockWithin (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (g : CoupledProxyGrowth G B) {back shift : ℝ} (window : CoupledShiftWindow G B g back shift)
    {v : ℝ} (controlClock : ClockValuesAtMost Q.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (prelim : PreliminaryCoupledDecay G B) (rules : A.PrecedingFreeRules p)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog)
    {e : ℝ} (he : 0 < e) (angles : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {N L₀ : ℝ} (hN : 0 ≤ N) (speed : GapSpeedBelow A N L₀)
    {acoef : ℝ} (hacoef : 0 < acoef)
    (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    {σ₀ ε₀ older : ℝ} (hσ₀ : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (joinPaid : PrecedingJoinSourceFloor G σ₀)
    (older0 : 0 < older)
    (gain : ∀ i (j r : Fin m) (u : ℝ), j < r → (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog r u ≤ (A.test i).path.referenceLog j u →
      older ≤ Real.exp (((A.test i).path.referenceLog j u -
        (A.test i).path.referenceLog r u) / 2))
    (olderPaid : JoinSourceFloorWithGain G σ₀ older)
    (hε : ∑ j, Q.epsilon j ≤ ε₀) :
    ∃ U : PrecedingTransitionUpgrade G B,
      weightedUpgradeRate m σ₀ e B.comparison N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ cLog * Real.log 3 + 2 + (shift + g.backstep) ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  obtain ⟨R', A', E', G', Q', B', g', L, paths, decay, _, controlAngles,
    comparison, memberAngles, starts, controlFar, proxyFar, copied, backUpgrade⟩ := exists_shifted_columns_with_source_measures Q window
  have angles' (i : ι) (j : Fin m) (hj : j < p) : e ≤ (A'.test i).geometry.epsilon j := by
    rw [memberAngles i j]
    exact angles i j hj
  have rate' : ReferenceRateBelow A' cLog := by
    intro i j u past
    rw [paths i]
    rw [starts i] at past
    exact rate i j u past
  have speed' : GapSpeedBelow A' N L₀ := by
    intro i j hj u past hn hg
    rw [paths i] at hn hg ⊢
    rw [starts i] at past
    exact speed i j hj u past hn hg
  have gain' : ∀ i (j r : Fin m) (u : ℝ), j < r → (A'.test i).geometry.commonStart < u →
      (A'.test i).path.referenceLog r u ≤ (A'.test i).path.referenceLog j u →
      older ≤ Real.exp (((A'.test i).path.referenceLog j u - (A'.test i).path.referenceLog r u) / 2) := by
    intro i j r u earlier past ordered
    rw [paths i] at ordered ⊢
    rw [starts i] at past
    exact gain i j r u earlier past ordered
  have rules' : A'.PrecedingFreeRules p := by
    intro i hp t hnode
    obtain ⟨seq, q, d, tuning, rule⟩ := rules i hp t hnode
    exact ⟨seq, q, d, tuning, (paths i).symm ▸ rule⟩
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof G' Q'
  have controlClock' : ClockValuesAtMost Q'.far.threshold v := controlFar.symm ▸ controlClock
  have proxyClock' : ClockValuesAtMost B'.far.threshold v := proxyFar.symm ▸ proxyClock
  obtain ⟨X, ratClock, ratio, -, -, -⟩ := exists_explicit_source_ratios_clockWithin G' Q' S B' g'
    proxyClock' controlClock' e he angles' N L₀ hN speed' acoef hacoef coeff
  obtain ⟨W, _⟩ := exists_weighted_maximum_precision G' Q' B' g' X.toRatios L (decay prelim)
  have hε' : ∑ j, Q'.epsilon j ≤ ε₀ := by rwa [controlAngles]
  obtain ⟨U', weight, margin, upgradeClock⟩ := preceding_upgrade_of_measured_sources_clockWithin G' Q' B' g' X ratio
    ratClock proxyClock' controlClock' L W (decay prelim) rules'
    e he angles' N L₀ hN speed' acoef hacoef coeff σ₀ B'.comparison ε₀ hσ₀ hσ1 (copied.precedingFloor joinPaid)
    older0 gain' (copied.joinFloorWithGain olderPaid) le_rfl hε' hcLog rate'
  obtain ⟨U, hprec, hmargin, sameThreshold⟩ := backUpgrade U'
  refine ⟨U, ?_, ?_, sameThreshold.symm ▸ upgradeClock⟩
  · rwa [← comparison, hprec]
  · rw [hmargin]
    exact add_le_add_left margin _

#print axioms precedingUpgrade_of_measured_shift_window_clockWithin
#print axioms CopiedSourceMeasures.boundedFloor
#print axioms CopiedSourceMeasures.rectangleFloor

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.NumberWeightedPrecision
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalMovedColumnsClock
import Hilbert16.CleanRoom.Calculus.TerminalRatioRecordClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedUpgradeClock
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SourceEnvelopePackage
/-! # The weighted upgrade at prescribed left columns

Source: `03-separation.tex:91–112,799–1058,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The upgrade preserves the numerical bounds when returned to the original path. -/
theorem precedingUpgrade_of_shift_window_clockWithin (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (g : CoupledProxyGrowth G B) {back shift : ℝ} (window : CoupledShiftWindow G B g back shift)
    {v : ℝ} (controlClock : ClockValuesAtMost Q.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (prelim : PreliminaryCoupledDecay G B) (rules : A.PrecedingFreeRules p)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog)
    {e : ℝ} (he : 0 < e) (angles : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    {N L₀ : ℝ} (hN : 0 ≤ N) (speed : GapSpeedBelow A N L₀)
    {acoef : ℝ} (hacoef : 0 < acoef)
    (coeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    {σ₀ ε₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ G.sourcePrecision)
    (hε : ∑ j, Q.epsilon j ≤ ε₀) :
    ∃ U : PrecedingTransitionUpgrade G B,
      weightedUpgradeRate m σ₀ e B.comparison N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ cLog * Real.log 3 + 2 + (shift + g.backstep) ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  obtain ⟨R', A', E', G', Q', B', g', L, paths, decay, precision, controlAngles,
    comparison, memberAngles, starts, controlFar, proxyFar, backUpgrade⟩ := exists_shifted_columns_with_thresholds Q window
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
  have rules' : A'.PrecedingFreeRules p := by
    intro i hp t hnode
    obtain ⟨seq, q, d, tuning, rule⟩ := rules i hp t hnode
    exact ⟨seq, q, d, tuning, (paths i).symm ▸ rule⟩
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof G' Q'
  have controlClock' : ClockValuesAtMost Q'.far.threshold v := controlFar.symm ▸ controlClock
  have proxyClock' : ClockValuesAtMost B'.far.threshold v := proxyFar.symm ▸ proxyClock
  obtain ⟨X, ratClock, ratio, -, -, -⟩ := exists_explicit_source_ratios_clockWithin G' Q' S B' g'
    proxyClock' controlClock' e he angles' N L₀ hN speed' acoef hacoef coeff
  obtain ⟨W, hW⟩ := exists_weighted_maximum_precision G' Q' B' g' X.toRatios L (decay prelim)
  have hσ' : σ₀ ≤ G'.sourcePrecision := by rwa [precision]
  have hσW : σ₀ ≤ W.precision := by rwa [hW]
  have hε' : ∑ j, Q'.epsilon j ≤ ε₀ := by rwa [controlAngles]
  obtain ⟨U', weight, margin, upgradeClock⟩ := preceding_upgrade_of_weighted_ge_within_clockWithin G' Q' B' g' X ratio
    ratClock proxyClock' controlClock' L W rules'
    e he angles' N L₀ hN speed' acoef hacoef coeff σ₀ B'.comparison ε₀ hσ₀ hσW hσ' le_rfl hε' hcLog rate'
  obtain ⟨U, hprec, hmargin, sameThreshold⟩ := backUpgrade U'
  refine ⟨U, ?_, ?_, sameThreshold.symm ▸ upgradeClock⟩
  · rwa [← comparison, hprec]
  · rw [hmargin]
    exact add_le_add_left margin _

#print axioms precedingUpgrade_of_shift_window_clockWithin

end Hilbert16.CleanRoom

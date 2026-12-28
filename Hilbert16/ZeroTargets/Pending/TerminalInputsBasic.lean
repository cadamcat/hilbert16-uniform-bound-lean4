import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.RootTargets.RootThreshold
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# Elementary facts about the terminal source constants

The precision is positive and at most half the coupled source precision and every old source
precision; the terminal constant is positive and dominates the source and jet terms; the left
edges are ordered; the field constant dominates the collar bound.
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace TerminalSourceInputs

variable {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
  {last : p.val + 1 = m}

/-- The elementary facts about the constants of the terminal source inputs.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem basic (I : TerminalSourceInputs G a last) :
    0 < I.globalGap ∧ 0 < I.marginLower ∧ 0 < I.sourcePrecision ∧
    I.sourcePrecision ≤ G.coupled.sourcePrecision / 2 ∧
    (∀ sign q, I.sourcePrecision ≤ (I.oldSource sign q).precision) ∧
    0 < I.terminalConstant ∧
    G.coupled.commonBound * Real.exp I.sourceFactor ≤ I.terminalConstant ∧
    I.jetInflation ≤ I.terminalConstant ∧
    G.test.path.start < I.leftEdge ∧ G.test.geometry.commonStart ≤ I.leftEdge ∧
    I.left ≤ I.leftEdge ∧ I.leftEdge ≤ I.fieldLeft ∧ I.innerShift ≤ I.fieldLeft ∧
    I.terminalConstant ≤ I.fieldConstant ∧
    I.terminalConstant + I.coefficientBound ≤ I.fieldConstant := by
  classical
  have hpositiveGaps : ∀ (sign : Bool) (x : ℝ), x ∈ I.positiveGaps sign → 0 < x := by
    intro sign x hx
    simp only [TerminalSourceInputs.positiveGaps, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter] at hx
    rcases hx with hx | ⟨c, hc, hx⟩
    · rw [hx]
      linarith [I.budget_gt sign]
    · rw [← hx]
      exact sub_pos.mpr (of_decide_eq_true hc.2)
  have hglobalGap : 0 < I.globalGap := by
    simp only [TerminalSourceInputs.globalGap]
    exact lt_min (hpositiveGaps true _ (Finset.min'_mem _ _))
      (hpositiveGaps false _ (Finset.min'_mem _ _))
  have hmarginLower : 0 < I.marginLower := by
    simp only [TerminalSourceInputs.marginLower]
    exact div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num)
  have hsourcePrecision : 0 < I.sourcePrecision := by
    simp only [TerminalSourceInputs.sourcePrecision]
    exact lt_min (div_pos G.coupled.sourcePrecision_positive (by norm_num))
      (div_pos (mul_pos hglobalGap hmarginLower) (by norm_num))
  have hsourcePrecisionLe : I.sourcePrecision ≤ G.coupled.sourcePrecision / 2 := by
    simp only [TerminalSourceInputs.sourcePrecision]
    exact min_le_left _ _
  have holdSource : ∀ sign q, I.sourcePrecision ≤ (I.oldSource sign q).precision := by
    intro sign q
    have hhalf : I.sourcePrecision ≤ G.coupled.sourcePrecision := by
      linarith [hsourcePrecisionLe, G.coupled.sourcePrecision_positive]
    exact hhalf.trans (by
      simpa [TerminalSourceInputs.oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
        using G.coupled.source_precision () sign q)
  have hchildCountNonneg : 0 ≤ I.childCount := by
    simp only [TerminalSourceInputs.childCount]
    exact (Nat.cast_nonneg _).trans (le_max_left _ _)
  have hscaleFactorGe : 1 ≤ I.scaleFactor := by
    simp only [TerminalSourceInputs.scaleFactor]
    exact (le_max_left (1 : ℝ) |a|).trans (le_max_left _ _)
  have hwordInflationNonneg : 0 ≤ I.wordInflation := by
    simp only [TerminalSourceInputs.wordInflation]
    refine Finset.sum_nonneg ?_
    intro w _
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _)
  have hjetInflationNonneg : 0 ≤ I.jetInflation := by
    simp only [TerminalSourceInputs.jetInflation]
    exact mul_nonneg hwordInflationNonneg
      (add_nonneg G.coupled.bounds.constant_positive.le
        (mul_nonneg hchildCountNonneg I.jetBound_nonneg))
  have hsourceTermNonneg : 0 ≤ G.coupled.commonBound * Real.exp I.sourceFactor :=
    mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le
  have hboundsNonneg : 0 ≤ G.coupled.bounds.constant :=
    G.coupled.bounds.constant_positive.le
  have hproductNonneg : 0 ≤ I.childCount * I.coefficientBound :=
    mul_nonneg hchildCountNonneg I.coefficientBound_nonneg
  have hterminalPositive : 0 < I.terminalConstant := by
    simp only [TerminalSourceInputs.terminalConstant]
    linarith
  have hcommonLe : G.coupled.commonBound * Real.exp I.sourceFactor ≤ I.terminalConstant := by
    simp only [TerminalSourceInputs.terminalConstant]
    linarith
  have hjetLe : I.jetInflation ≤ I.terminalConstant := by
    simp only [TerminalSourceInputs.terminalConstant]
    linarith
  have hstartLt : G.test.path.start < I.leftEdge := by
    simp only [TerminalSourceInputs.leftEdge]
    have hinner : G.test.path.start <
        max (G.test.path.start + 1) G.test.geometry.commonStart :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact hinner.trans_le (le_max_left _ _)
  have hcommonStartLe : G.test.geometry.commonStart ≤ I.leftEdge := by
    simp only [TerminalSourceInputs.leftEdge]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hleftLe : I.left ≤ I.leftEdge := by
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hleftEdgeLeField : I.leftEdge ≤ I.fieldLeft := by
    simp only [TerminalSourceInputs.fieldLeft]
    exact le_max_left _ _
  have hinnerShiftLeField : I.innerShift ≤ I.fieldLeft := by
    simp only [TerminalSourceInputs.fieldLeft]
    exact le_max_right _ _
  have hterminalLeField : I.terminalConstant ≤ I.fieldConstant := by
    simp only [TerminalSourceInputs.fieldConstant]
    exact le_max_left _ _
  have hgrowthSlopeNonneg : 0 ≤ I.growthSlope := by
    simp only [TerminalSourceInputs.growthSlope]
    have h := I.growth.constant_positive.le
    have h' := abs_nonneg a
    linarith
  have hcollarLe : I.terminalConstant + I.coefficientBound ≤ I.fieldConstant := by
    have hlevel : I.terminalConstant + I.coefficientBound ≤
        I.terminalConstant + I.coefficientBound + 1 := by linarith
    have hexpLevel : I.terminalConstant + I.coefficientBound + 1 ≤
        Real.exp (I.terminalConstant + I.coefficientBound + 1) := by
      linarith [Real.add_one_le_exp (I.terminalConstant + I.coefficientBound + 1)]
    have hwide : Real.exp (I.terminalConstant + I.coefficientBound + 1) ≤
        Real.exp (I.terminalConstant + I.coefficientBound + 1 +
          8 * (4 * I.growthSlope + 1)) := by
      apply Real.exp_le_exp.mpr
      have h8 : 0 ≤ 8 * (4 * I.growthSlope + 1) := by linarith
      linarith
    have hinner : Real.exp (I.terminalConstant + I.coefficientBound + 1 +
          8 * (4 * I.growthSlope + 1)) ≤
        Real.exp (I.terminalConstant + I.coefficientBound + 1 +
          8 * (4 * I.growthSlope + 1)) + 1 := by
      linarith [Real.exp_pos (I.terminalConstant + I.coefficientBound + 1 +
        8 * (4 * I.growthSlope + 1))]
    simp only [TerminalSourceInputs.fieldConstant]
    exact (hlevel.trans (hexpLevel.trans (hwide.trans hinner))).trans (le_max_right _ _)
  exact ⟨hglobalGap, hmarginLower, hsourcePrecision, hsourcePrecisionLe, holdSource,
    hterminalPositive, hcommonLe, hjetLe, hstartLt, hcommonStartLe, hleftLe,
    hleftEdgeLeField, hinnerShiftLeField, hterminalLeField, hcollarLe⟩

theorem sourcePrecision_pos (I : TerminalSourceInputs G a last) : 0 < I.sourcePrecision :=
  I.basic.2.2.1

theorem sourcePrecision_le_half (I : TerminalSourceInputs G a last) :
    I.sourcePrecision ≤ G.coupled.sourcePrecision / 2 :=
  I.basic.2.2.2.1

theorem sourcePrecision_le_old (I : TerminalSourceInputs G a last) (sign : Bool)
    (q : Fin (G.coupled.packet () sign).sourceCount) :
    I.sourcePrecision ≤ (I.oldSource sign q).precision :=
  I.basic.2.2.2.2.1 sign q

theorem terminalConstant_pos (I : TerminalSourceInputs G a last) : 0 < I.terminalConstant :=
  I.basic.2.2.2.2.2.1

theorem commonBound_le_terminalConstant (I : TerminalSourceInputs G a last) :
    G.coupled.commonBound * Real.exp I.sourceFactor ≤ I.terminalConstant :=
  I.basic.2.2.2.2.2.2.1

theorem jetInflation_le_terminalConstant (I : TerminalSourceInputs G a last) :
    I.jetInflation ≤ I.terminalConstant :=
  I.basic.2.2.2.2.2.2.2.1

theorem start_lt_leftEdge (I : TerminalSourceInputs G a last) :
    G.test.path.start < I.leftEdge :=
  I.basic.2.2.2.2.2.2.2.2.1

theorem commonStart_le_leftEdge (I : TerminalSourceInputs G a last) :
    G.test.geometry.commonStart ≤ I.leftEdge :=
  I.basic.2.2.2.2.2.2.2.2.2.1

theorem left_le_leftEdge (I : TerminalSourceInputs G a last) : I.left ≤ I.leftEdge :=
  I.basic.2.2.2.2.2.2.2.2.2.2.1

theorem leftEdge_le_fieldLeft (I : TerminalSourceInputs G a last) : I.leftEdge ≤ I.fieldLeft :=
  I.basic.2.2.2.2.2.2.2.2.2.2.2.1

/-- The selected domain starts at the same left edge used for the estimates.
Source: 03-separation.tex:91–112,1118–1136. -/
def windowNarrowing (I : TerminalSourceInputs G a last) : AngularNarrowing G.test.geometry p :=
  Hilbert16.PackageProofs.TerminalIsolation.terminalTailNarrowing I.narrowing I.fieldLeft
    (I.commonStart_le_leftEdge.trans I.leftEdge_le_fieldLeft)

theorem windowDomain (I : TerminalSourceInputs G a last) (sign : Bool) :
    terminalCoupledDomain I.windowNarrowing.geometry sign p =
      terminalCoupledDomain I.narrowing.geometry sign p ∩ {z | I.fieldLeft < z.re} :=
  Hilbert16.PackageProofs.TerminalIsolation.terminalTail_domain I.narrowing I.fieldLeft
    (I.commonStart_le_leftEdge.trans I.leftEdge_le_fieldLeft) sign

theorem windowCollar (I : TerminalSourceInputs G a last) {sign : Bool} {z : ℂ}
    (hz : z ∈ (I.windowNarrowing.geometry.room sign p).collar) :
    z ∈ (I.narrowing.geometry.room sign p).collar ∧ I.fieldLeft < z.re :=
  Hilbert16.PackageProofs.TerminalIsolation.terminalTail_collar I.narrowing I.fieldLeft
    (I.commonStart_le_leftEdge.trans I.leftEdge_le_fieldLeft) sign hz

theorem prefix_domain (I : TerminalSourceInputs G a last) {sign : Bool} {z : ℂ}
    (hz : z ∈ (I.narrowing.geometry.room sign p).collar) (hl : I.leftEdge < z.re) :
    z ∈ (G.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ :=
  (I.evaluation sign).atom_domains (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (by simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms])
    ⟨hz, I.inWindow_of_leftEdge hl.le⟩

theorem innerShift_le_fieldLeft (I : TerminalSourceInputs G a last) :
    I.innerShift ≤ I.fieldLeft :=
  I.basic.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem terminalConstant_le_fieldConstant (I : TerminalSourceInputs G a last) :
    I.terminalConstant ≤ I.fieldConstant :=
  I.basic.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem collar_le_fieldConstant (I : TerminalSourceInputs G a last) :
    I.terminalConstant + I.coefficientBound ≤ I.fieldConstant :=
  I.basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end TerminalSourceInputs

end Hilbert16.ZeroTargets

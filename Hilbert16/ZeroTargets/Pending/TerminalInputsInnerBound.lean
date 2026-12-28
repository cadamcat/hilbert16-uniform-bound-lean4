import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.InnerBarrierMaximum
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodSlab
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.RateDefects
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalInputsCollarBound
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The terminal value on the inner good domain

Past the left edge of the field, the full coupled value times the normalizer is bounded on the inner
good domain of the last band: a safe column, the free-logarithm barrier, the half-strip defect
correction and the maximum principle.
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

/- The precision, the gap and the terminal constant are positive: the gap is the minimum of the
positive gaps to the later bounded children and to the budget, and every summand of the terminal
constant is nonnegative.
Source: 03-separation.tex:1065–1147. -/
private theorem constantsPos (I : TerminalSourceInputs G a last) :
    0 < I.globalGap ∧ 0 < I.marginLower ∧ 0 < I.sourcePrecision ∧ 0 < I.terminalConstant := by
  have hminimumGapPositive (s : Bool) :
      0 < (I.positiveGaps s).min'
        ⟨I.budget s - a, Finset.mem_insert_self _ _⟩ := by
    have hmem := Finset.min'_mem (I.positiveGaps s)
      ⟨I.budget s - a, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp hmem with heq | hgap
    · rw [heq]
      linarith [I.budget_gt s]
    · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hgap
      rw [← heq]
      exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
  have hgapPos : 0 < I.globalGap := by
    dsimp [TerminalSourceInputs.globalGap]
    exact lt_min (hminimumGapPositive true) (hminimumGapPositive false)
  have hmarginPos : 0 < I.marginLower := by
    dsimp [TerminalSourceInputs.marginLower]
    exact div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num)
  have hprecPos : 0 < I.sourcePrecision := by
    dsimp [TerminalSourceInputs.sourcePrecision]
    exact lt_min (by linarith [G.coupled.sourcePrecision_positive])
      (by linarith [mul_pos hgapPos hmarginPos])
  have hchildCountNonneg : 0 ≤ I.childCount := by
    dsimp [TerminalSourceInputs.childCount]
    positivity
  have hscaleFactorNonneg : 0 ≤ I.scaleFactor := by
    dsimp [TerminalSourceInputs.scaleFactor]
    positivity
  have hwordInflationNonneg : 0 ≤ I.wordInflation := by
    dsimp [TerminalSourceInputs.wordInflation]
    apply Finset.sum_nonneg
    intro w hw
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg hscaleFactorNonneg _)
  have hjetInflationNonneg : 0 ≤ I.jetInflation := by
    dsimp [TerminalSourceInputs.jetInflation]
    exact mul_nonneg hwordInflationNonneg
      (add_nonneg G.coupled.bounds.constant_positive.le
        (mul_nonneg hchildCountNonneg I.jetBound_nonneg))
  have htermPos : 0 < I.terminalConstant := by
    have hsourceTerm : 0 ≤ G.coupled.commonBound * Real.exp I.sourceFactor :=
      mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le
    have hchildTerm : 0 ≤ I.childCount * I.coefficientBound :=
      mul_nonneg hchildCountNonneg I.coefficientBound_nonneg
    dsimp [TerminalSourceInputs.terminalConstant]
    linarith [G.coupled.bounds.constant_positive]
  exact ⟨hgapPos, hmarginPos, hprecPos, htermPos⟩

/- The normalizer is absorbed by the cost of every old source once the precision is lowered by the
source precision: before the cutoff start the source factor bounds it directly, and past the start
the cutoff estimate dominates its exponential by the baseline of the source mechanism, which the
cost dominates. The second case splits into the join mechanism, where the angular error of the join
cost is small, and the cutoff mechanism, where the leading coefficient of the cutoff rule pays for
the exponential of the reference logarithm.
Source: 03-separation.tex:1065–1147. -/
private theorem sourceFactorBound (I : TerminalSourceInputs G a last) (sign : Bool)
    (q : Fin (G.coupled.packet () sign).sourceCount) (z : ℂ)
    (hz : z ∈ (G.test.geometry.room sign ((G.coupled.packet () sign).sourceBand q)).domain)
    (hready : G.control.far.threshold.Ready G.test.path z.re)
    (hnz : ((G.coupled.packet () sign).source q).value z ≠ 0) :
    logPlusNorm (I.normalizer z) ≤
      ((I.oldSource sign q).precision - I.sourcePrecision) * (I.oldSource sign q).cost z +
        I.sourceFactor := by
  classical
  obtain ⟨-, -, hprecPos, -⟩ := I.constantsPos
  let sourceBand := (G.coupled.packet () sign).sourceBand q
  have hsourceBandLe : sourceBand ≤ p := (G.coupled.packet () sign).sourceBand_le q
  have hfreeNode : sourceBand ≤ F.freeNode I.lastFree := by
    rw [I.last_free]
    exact hsourceBandLe
  have hfreeJet := G.test.geometry.free_path_jets sign sourceBand I.lastFree 0 z
    hfreeNode (by omega) hz
  have hrealJetValue : realJet 0
      (fun u : ℝ => Complex.exp
        (G.test.path.freeLog ((u : ℂ) + Complex.I * (z.im : ℂ)) I.lastFree)) z.re =
        Complex.exp (G.test.path.freeLog z I.lastFree) := by
    simp only [realJet, Function.iterate_zero, id]
    have hzdecomp : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm]
      exact Complex.re_add_im z
    rw [hzdecomp]
  have hfreeJetBound : ‖Complex.exp (G.test.path.freeLog z I.lastFree)‖ ≤
      Real.exp (G.test.geometry.constant * G.test.path.referenceLog p z.re) := by
    calc
      ‖Complex.exp (G.test.path.freeLog z I.lastFree)‖ =
          ‖realJet 0
            (fun u : ℝ => Complex.exp
              (G.test.path.freeLog ((u : ℂ) + Complex.I * (z.im : ℂ)) I.lastFree)) z.re‖ :=
        congrArg norm hrealJetValue.symm
      _ ≤ Real.exp (G.test.geometry.constant *
          G.test.path.referenceLog (F.freeNode I.lastFree) z.re) := hfreeJet
      _ = Real.exp (G.test.geometry.constant * G.test.path.referenceLog p z.re) := by
        rw [I.last_free]
  have hsourceStart : G.test.geometry.commonStart < z.re := by
    rw [← G.test.geometry.common_start sign sourceBand]
    exact hz.1
  have hcostLowerCommon :
      G.coupled.sourcePrecision ≤ (I.oldSource sign q).costLower := by
    simpa [TerminalSourceInputs.oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
      G.coupled.source_cost () sign q
  have htargetHalf : I.sourcePrecision ≤ G.coupled.sourcePrecision / 2 := by
    dsimp [TerminalSourceInputs.sourcePrecision]
    exact min_le_left _ _
  have hprecisionRemainder : G.coupled.sourcePrecision / 2 ≤
      (I.oldSource sign q).precision - I.sourcePrecision := by
    have hprecEq : (I.oldSource sign q).precision =
        ((G.coupled.packet () sign).source q).precision := rfl
    have hcommon := G.coupled.source_precision () sign q
    linarith
  have hprecisionRemainderNonneg :
      0 ≤ (I.oldSource sign q).precision - I.sourcePrecision := by
    linarith [G.coupled.sourcePrecision_positive]
  have hcostLowerNonneg : 0 ≤ (I.oldSource sign q).costLower :=
    (I.oldSource sign q).costLower_positive.le
  obtain ⟨herrTol, hafterAt⟩ := I.source_points sign q z hz hready hnz
  · have herr := herrTol
    have habsRatio : |a| / (2 * (1 + |a|)) ≤ 1 / 2 := by
      have hden : 0 < 2 * (1 + |a|) :=
        mul_pos (by norm_num : (0 : ℝ) < 2)
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
            (le_add_of_nonneg_right (abs_nonneg a)))
      rw [div_le_iff₀ hden]
      have hhalf : (1 / 2) * (2 * (1 + |a|)) = 1 + |a| := by ring
      rw [hhalf]
      exact le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    have hsmallA : |a| * (G.coupled.sourcePrecision ^ 2 / (2 * (1 + |a|))) ≤
        G.coupled.sourcePrecision ^ 2 / 2 := by
      calc
        |a| * (G.coupled.sourcePrecision ^ 2 / (2 * (1 + |a|))) =
            G.coupled.sourcePrecision ^ 2 * (|a| / (2 * (1 + |a|))) := by
              rw [div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv]
        _ ≤ G.coupled.sourcePrecision ^ 2 * (1 / 2) :=
          mul_le_mul_of_nonneg_left habsRatio (sq_nonneg _)
        _ = G.coupled.sourcePrecision ^ 2 / 2 := by ring
    have hsmallFactor : |a| * G.test.geometry.error.value z.re ≤
        ((I.oldSource sign q).precision - I.sourcePrecision) *
          (I.oldSource sign q).costLower := by
      calc
        |a| * G.test.geometry.error.value z.re ≤
            |a| * (G.coupled.sourcePrecision ^ 2 / (2 * (1 + |a|))) :=
          mul_le_mul_of_nonneg_left herr (abs_nonneg _)
        _ ≤ G.coupled.sourcePrecision ^ 2 / 2 := hsmallA
        _ = (G.coupled.sourcePrecision / 2) * G.coupled.sourcePrecision := by ring
        _ ≤ ((I.oldSource sign q).precision - I.sourcePrecision) *
              (I.oldSource sign q).costLower :=
            mul_le_mul hprecisionRemainder hcostLowerCommon
              G.coupled.sourcePrecision_positive.le hprecisionRemainderNonneg
    cases hmech : (I.oldSource sign q).mechanism with
    | join t ht =>
        have hsupport := (I.oldSource sign q).support hnz
        rw [hmech] at hsupport
        have hcollar : z ∈ (G.test.geometry.room sign t).collar := by
          simpa [SourceMechanism.region] using hsupport
        have htp : t < p := lt_of_lt_of_le ht hsourceBandLe
        have hdeterminationDomain := G.test.geometry.domain_inside sign t hcollar.1
        have hfree := (G.test.geometry.determination sign t).free_identity z
          hdeterminationDomain I.lastFree
        have hfreeP : (G.test.geometry.determination sign t).logarithm p z =
            G.test.path.freeLog z I.lastFree := by
          simpa only [I.last_free] using hfree
        have hscale : (G.test.geometry.determination sign t).scale p z =
            Complex.exp (G.test.path.freeLog z I.lastFree) := by
          rw [BandDetermination.scale, hfreeP]
        have hnormalizerScale : I.normalizer z =
            Complex.exp ((a : ℂ) *
              (G.test.geometry.determination sign t).scale p z) := by
          simp only [TerminalSourceInputs.normalizer]
          rw [← hscale]
        have hlogNorm := terminalLogPlusNorm_expLinear a
          ((G.test.geometry.determination sign t).scale p z)
        have hscaleLater := G.test.geometry.later_join_cost sign t p z htp hcollar
        have hjoinCostNonneg : 0 ≤ G.test.path.joinCost t z.re :=
          div_nonneg (Real.exp_pos _).le
            (G.test.geometry.rates_positive sign t z.re hcollar.1.1).le
        have hcost := (I.oldSource sign q).cost_comparison z hz hready hnz
        have hcost' : (I.oldSource sign q).costLower * G.test.path.joinCost t z.re ≤
            (I.oldSource sign q).cost z := by
          simpa [SourceMechanism.baseline, hmech] using hcost
        have hhigh : logPlusNorm (I.normalizer z) ≤
            ((I.oldSource sign q).precision - I.sourcePrecision) *
              (I.oldSource sign q).cost z := by
          rw [hnormalizerScale]
          calc
            logPlusNorm (Complex.exp ((a : ℂ) *
                (G.test.geometry.determination sign t).scale p z)) ≤
                |a| * |((G.test.geometry.determination sign t).scale p z).re| := hlogNorm
            _ ≤ |a| * (G.test.geometry.error.value z.re *
                  G.test.path.joinCost t z.re) :=
              mul_le_mul_of_nonneg_left hscaleLater (abs_nonneg _)
            _ = (|a| * G.test.geometry.error.value z.re) *
                  G.test.path.joinCost t z.re := by ring
            _ ≤ ((I.oldSource sign q).precision - I.sourcePrecision) *
                  (I.oldSource sign q).costLower * G.test.path.joinCost t z.re :=
              mul_le_mul_of_nonneg_right hsmallFactor hjoinCostNonneg
            _ ≤ ((I.oldSource sign q).precision - I.sourcePrecision) *
                  (I.oldSource sign q).cost z := by
              calc
                _ = ((I.oldSource sign q).precision - I.sourcePrecision) *
                    ((I.oldSource sign q).costLower * G.test.path.joinCost t z.re) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hcost' hprecisionRemainderNonneg
        calc
          logPlusNorm (I.normalizer z) ≤
              ((I.oldSource sign q).precision - I.sourcePrecision) *
                (I.oldSource sign q).cost z := hhigh
          _ ≤ ((I.oldSource sign q).precision - I.sourcePrecision) *
              (I.oldSource sign q).cost z + I.sourceFactor :=
            le_add_of_nonneg_right I.sourceFactor_nonneg
    | cutoff c r hrj hdep hzeros cosine hlater =>
        obtain ⟨child, _hchildGt, hchildPos, hchildBefore⟩ := F.leading r hdep
        have hchildAfter : sourceBand ≤ child :=
          terminal_cutoff_leading_at_or_after_band hchildPos hzeros
        have hchildLeP : child ≤ p := terminalIndexLeLast last child
        rcases hafterAt with
          ⟨herrCut, himCut, hgapCut, hantiCut, hdomCut⟩
        have him : |z.im| ≤ 1 := himCut sign sourceBand z rfl hz
        have hsideOr : signedHeight sign z ≤
            (G.test.geometry.room sign sourceBand).side z.re ∨ ∀ l, ¬ child < l := by
          rcases lt_or_eq_of_le hchildLeP with hlt | heq
          · refine Or.inl ?_
            have hsourceLt : sourceBand < p := hchildAfter.trans_lt hlt
            have hstop :=
              (G.coupled.packet () sign).source_stops_at_join q z hnz hsourceLt
            have hstartRoom : (G.test.geometry.room sign sourceBand).start < z.re := by
              rw [G.test.geometry.common_start]
              exact hsourceStart
            exact terminalStopsBelowSide G.test.geometry hstartRoom hstop
          · refine Or.inr ?_
            intro l hl
            rw [heq] at hl
            rw [Fin.lt_def] at hl
            have := l.isLt
            omega
        have hlower := terminalCutoffLogLower G.control I.cutoff.delta_pos
          I.cutoff.coeffMin_pos I.cutoff.coeffMin_le I.cutoff.coeff_tail
          (terminalReadyTail G a G.coupled.sourcePrecision I.cutoff)
          hz hsideOr him herrCut (fun l hl => hgapCut child l hl) hdep hrj hchildAfter
          hchildPos hchildBefore
        have hchildLog : 0 ≤ G.test.path.referenceLog child z.re :=
          le_trans zero_le_one
            (G.test.geometry.reference_positive sign sourceBand child z.re hz.1).le
        have hsec : ∀ l, cosine = some l →
            Real.log (1 + G.test.path.referenceLog l z.re) ≤
              G.test.path.referenceLog child z.re + Real.log I.cutoff.cosineK := by
          intro l hl
          exact I.cutoff.cosine_log r child l z.re hsourceStart hdep
            (le_trans hrj.le (hlater l hl)) hchildBefore hantiCut
        have herrOne : G.test.geometry.error.value z.re ≤ 1 :=
          le_trans (le_trans herrCut (min_le_right _ _)) (by norm_num)
        have hbaseExp := terminalCutoffBaselineGe G.control (cosine := cosine) hz hlower
          herrOne I.cutoff.cosineK_one hchildLog hlater hsec
        have hbaseMech : Real.exp
            ((I.cutoff.coeffMin * G.test.path.scale child z.re) /
              (2 * (G.family.commonBound + 1) *
                (1 + G.test.path.referenceLog child z.re) ^ (G.control.bufferPower + 5)) -
              (G.request.taylorOrder + 2 : ℝ) * G.family.commonBound -
              (1 + (G.control.bufferPower : ℝ) *
                (G.test.path.referenceLog child z.re + Real.log I.cutoff.cosineK))) ≤
            (SourceMechanism.baseline sign G.test (I.oldSource sign q).mechanism) z := by
          rw [hmech]
          cases cosine <;> simpa [SourceMechanism.baseline] using hbaseExp
        have hlogNorm : logPlusNorm (I.normalizer z) ≤
            |a| * Real.exp (G.test.geometry.constant *
              G.test.path.referenceLog p z.re) := by
          simpa only [TerminalSourceInputs.normalizer] using
            terminalNormalizerFarBound a hfreeJetBound
        have hdomExp := terminalDominationExp (hdomCut child)
        have hcost' : (I.oldSource sign q).costLower *
            (SourceMechanism.baseline sign G.test (I.oldSource sign q).mechanism) z ≤
            (I.oldSource sign q).cost z :=
          (I.oldSource sign q).cost_comparison z hz hready hnz
        have hCLp : 0 ≤ Real.exp (G.test.geometry.constant *
            G.test.path.referenceLog p z.re) := (Real.exp_pos _).le
        have hfactor := terminalFactorFromDomination hlogNorm
          (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) hCLp
          G.coupled.sourcePrecision_positive.le hdomExp hbaseMech hprecisionRemainder
          hcostLowerCommon hprecisionRemainderNonneg
          ((Real.exp_pos _).le.trans hbaseMech) hcost'
        exact hfactor.trans (le_add_of_nonneg_right I.sourceFactor_nonneg)

set_option maxHeartbeats 2000000 in
/-- The normalized full coupled value is bounded on the inner good domain past the field's left edge.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem inner_bound (I : TerminalSourceInputs G a last) (z₀ : ℂ)
    (hz₀ : z₀ ∈ Hilbert16.Separation.innerGoodDomain G.test.geometry p)
    (hleft : I.fieldLeft < z₀.re) :
    ‖Hilbert16.Separation.fullCoupledValue G.coupled () z₀ * I.normalizer z₀‖ ≤
      Real.exp (I.terminalConstant + I.coefficientBound + 1 + 8 * (4 * I.growthSlope + 1)) + 1 := by
  classical
  obtain ⟨-, -, hprecPos, htermPos⟩ := I.constantsPos
  have htermNonneg : 0 ≤ I.terminalConstant := htermPos.le
  have hgrowthSlopePos : 0 < I.growthSlope := by
    dsimp [TerminalSourceInputs.growthSlope]
    exact add_pos_of_pos_of_nonneg I.growth.constant_positive (abs_nonneg a)
  set safeCoefficient : ℝ := 4 * I.growthSlope + 1 with hsafeCoefficient
  have hsafeCoefficientPos : 0 < safeCoefficient := by rw [hsafeCoefficient]; linarith
  set collarBound : ℝ := I.terminalConstant + I.coefficientBound with hcollarBound
  set barrierLevel : ℝ := collarBound + 1 with hbarrierLevel
  have hbarrierNonneg : 0 ≤ barrierLevel := by
    rw [hbarrierLevel, hcollarBound]
    linarith [I.coefficientBound_nonneg]
  have hsourceAmplitudeNonneg : 0 ≤ I.sourceAmplitude := by
    dsimp [TerminalSourceInputs.sourceAmplitude]
    exact mul_nonneg
      (mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le)
      (inv_nonneg.mpr (mul_nonneg hprecPos.le I.envelope.costConstant_positive.le))
  have hdefectNonneg : 0 ≤ I.defectAmplitude := by
    dsimp [TerminalSourceInputs.defectAmplitude]
    exact mul_nonneg (Nat.cast_nonneg _) hsourceAmplitudeNonneg
  have hstripNonneg : 0 ≤ I.stripWidth := by
    dsimp [TerminalSourceInputs.stripWidth]
    positivity
  have hsGrowthLe : I.growthShift ≤ I.shiftBundle := by
    dsimp [TerminalSourceInputs.shiftBundle]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hsFarLe : I.farShift ≤ I.shiftBundle := by
    dsimp [TerminalSourceInputs.shiftBundle]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hsEnvLe : I.envelopeShift ≤ I.shiftBundle := by
    dsimp [TerminalSourceInputs.shiftBundle]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hsAngleLe : I.barrierShift ≤ I.shiftBundle := by
    dsimp [TerminalSourceInputs.shiftBundle]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hbackstepLe : I.growth.backstep ≤ I.shiftBundle := by
    dsimp [TerminalSourceInputs.shiftBundle]
    exact le_max_right _ _
  have hshiftNonneg : 0 ≤ I.shiftBundle := I.growthShift_nonneg.trans hsGrowthLe
  have hInnerBound : ∀ z : ℂ, z ∈ Hilbert16.Separation.innerGoodDomain G.test.geometry p →
      I.fieldLeft < z.re →
      ‖Hilbert16.Separation.fullCoupledValue G.coupled () z * I.normalizer z‖ ≤
        Real.exp (I.terminalConstant + I.coefficientBound + 1 +
          8 * (4 * I.growthSlope + 1)) + 1 := by
    intro z₀ hz₀ hz₀left
    let geom := G.test.geometry
    let normalized : ℂ → ℂ := fun w =>
      Hilbert16.Separation.fullCoupledValue G.coupled () w * I.normalizer w
    set columnStart : ℝ := z₀.re - I.backShift - |G.request.safeIntervalLength| - 1
      with hcolumnStart
    have hz₀big : I.innerShift < z₀.re := (le_max_right I.leftEdge I.innerShift).trans_lt hz₀left
    have hinnerShiftEq : I.innerShift =
        max (max I.leftEdge geom.commonStart) I.correctionFloor + I.shiftBundle +
          I.backShift + |G.request.safeIntervalLength| + 1 := rfl
    have hcolumnFloor : max (max I.leftEdge geom.commonStart) I.correctionFloor +
        I.shiftBundle < columnStart := by
      rw [hcolumnStart]
      rw [hinnerShiftEq] at hz₀big
      linarith
    have hcolumnCommon : geom.commonStart + I.shiftBundle < columnStart := by
      have hbase : geom.commonStart ≤ max (max I.leftEdge geom.commonStart) I.correctionFloor :=
        (le_max_right I.leftEdge geom.commonStart).trans (le_max_left _ _)
      linarith
    have hcolumnLeft : I.leftEdge < columnStart := by
      have hbase : I.leftEdge ≤ max (max I.leftEdge geom.commonStart) I.correctionFloor :=
        (le_max_left I.leftEdge geom.commonStart).trans (le_max_left _ _)
      linarith
    have hcolumnNeed : I.correctionFloor < columnStart := by
      have hbase : I.correctionFloor ≤ max (max I.leftEdge geom.commonStart) I.correctionFloor :=
        le_max_right _ _
      linarith [hcolumnFloor, hshiftNonneg]
    have hcolumnGrowth : geom.commonStart + I.growthShift ≤ columnStart := by
      linarith [hcolumnCommon, hsGrowthLe]
    have hcolumnFar : geom.commonStart + I.farShift ≤ columnStart := by
      linarith [hcolumnCommon, hsFarLe]
    have hcolumnEnv : geom.commonStart + I.envelopeShift ≤ columnStart := by
      linarith [hcolumnCommon, hsEnvLe]
    have hcolumnAngle : geom.commonStart + I.barrierShift ≤ columnStart := by
      linarith [hcolumnCommon, hsAngleLe]
    have hcolumnBack : G.test.workingAnchor - G.request.backstep + I.growth.backstep ≤
        columnStart := by
      have hb : I.leftEdge ≤ max (max I.leftEdge geom.commonStart) I.correctionFloor :=
        (le_max_left _ _).trans (le_max_left _ _)
      linarith only [hb, I.window_le_leftEdge, hcolumnFloor, hbackstepLe]
    have hcolumnStrict : geom.commonStart < columnStart := by
      linarith [hsGrowthLe, hcolumnCommon]
    have hrooms : ∀ sign j, (geom.room sign j).start < columnStart := by
      intro sign j
      rw [geom.common_start]
      exact hcolumnStrict
    have hreadyColumn : ∀ u ∈ Set.Icc columnStart
        (columnStart + G.request.safeIntervalLength),
        I.growth.threshold.Ready G.test.path u := by
      intro u hu
      exact I.growth_ready () u (hcolumnGrowth.trans hu.1)
    obtain ⟨ub, hub, hsafe⟩ :=
      I.growth.safe_columns () columnStart hcolumnBack hrooms hreadyColumn
    have hubLeft : I.leftEdge < ub := lt_of_lt_of_le hcolumnLeft hub.1
    have hubStart : geom.commonStart < ub := lt_of_lt_of_le hcolumnStrict hub.1
    have hubNeed : I.correctionFloor ≤ ub := hcolumnNeed.le.trans hub.1
    have hubAngle : geom.commonStart + I.barrierShift ≤ ub := hcolumnAngle.trans hub.1
    have hubGrowth : geom.commonStart + I.growthShift ≤ ub := hcolumnGrowth.trans hub.1
    have hubFar : geom.commonStart + I.farShift ≤ ub := hcolumnFar.trans hub.1
    have hubEnv : geom.commonStart + I.envelopeShift ≤ ub := hcolumnEnv.trans hub.1
    have hubBack : G.test.workingAnchor - G.request.backstep + I.growth.backstep ≤ ub := hcolumnBack.trans hub.1
    have hubTarget : ub + I.backShift + 1 ≤ z₀.re := by
      have hubUpper := hub.2
      rw [hcolumnStart] at hubUpper
      have hlength : G.request.safeIntervalLength ≤ |G.request.safeIntervalLength| :=
        le_abs_self _
      linarith
    have hubStep : ub + I.backShift ≤ z₀.re := by linarith
    let U := Hilbert16.Separation.innerGoodDomain geom p ∩ {w : ℂ | ub < w.re}
    obtain ⟨hclU, hfrU⟩ :=
      Hilbert16.Separation.innerGoodDomain_slab_closure geom p hubStart
    have hUopen : IsOpen U :=
      (Hilbert16.Separation.innerGoodDomain_isOpen geom p).inter
        (isOpen_lt continuous_const Complex.continuous_re)
    have hpack : ∀ w ∈ closure U,
        geom.commonStart < w.re ∧ ub ≤ w.re ∧
        (∀ sign, signedHeight sign w ≤ (geom.room sign p).good w.re) ∧
        ∃ sign, w ∈ coupledDomain geom sign p ∧ w ∈ G.test.path.domain ∧
          Hilbert16.Separation.fullCoupledValue G.coupled () w =
            (G.coupled.packet () sign).value w ∧
          (G.coupled.packet () sign).rate p w =
            Complex.exp (G.test.path.freeLog w I.lastFree) := by
      intro w hw
      obtain ⟨hwub, hwh⟩ := hclU w hw
      have hstart : geom.commonStart < w.re := lt_of_lt_of_le hubStart hwub
      obtain ⟨sign, j, -, -, hroom, -, hcoupled⟩ :=
        terminalGood_band_piece geom p hstart hwh
      refine ⟨hstart, hwub, hwh, sign, hcoupled, geom.path_domain sign j hroom, ?_, ?_⟩
      · exact (Hilbert16.Separation.fullCoupledValue_eqOn G.control () sign) hcoupled
      · exact terminal_rate_eq_exp_freeLog (G.coupled.packet () sign) last I.lastFree I.last_free
          hcoupled
    have hUpath : U ⊆ G.test.path.domain := by
      intro w hw
      exact (hpack w (subset_closure hw)).2.2.2.choose_spec.2.1
    have hUfull : U ⊆ fullCoupledDomain geom p := by
      intro w hw
      exact ⟨(hpack w (subset_closure hw)).2.2.2.choose,
        (hpack w (subset_closure hw)).2.2.2.choose_spec.1⟩
    have hclPath : closure U ⊆ G.test.path.domain := by
      intro w hw
      exact (hpack w hw).2.2.2.choose_spec.2.1
    have hclFull : closure U ⊆ fullCoupledDomain geom p := by
      intro w hw
      exact ⟨(hpack w hw).2.2.2.choose, (hpack w hw).2.2.2.choose_spec.1⟩
    have hnormAbs : ∀ w, ‖I.normalizer w‖ =
        Real.exp (a * (Complex.exp (G.test.path.freeLog w I.lastFree)).re) := by
      intro w
      simp only [TerminalSourceInputs.normalizer, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnormalizerAnalytic : AnalyticOnNhd ℂ I.normalizer G.test.path.domain :=
      terminalNormalizer_analytic I.lastFree a
    have hnormalizerSmooth : ContDiffOn ℝ 1 I.normalizer G.test.path.domain :=
      AnalyticOnNhd.contDiffOn_of_completeSpace (n := (1 : ℕ∞))
        (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hnormalizerAnalytic)
    let Lfun : ℂ → ℂ := fun w => G.test.path.freeLog w I.lastFree
    let Zfun : ℂ → ℂ := fun w => Complex.exp (Lfun w)
    have hLat : ∀ w ∈ closure U, DifferentiableAt ℂ Lfun w := by
      intro w hw
      exact (analyticAt_pi_iff.mp (G.test.path.freeLog_analytic w
        ((hpack w hw).2.2.2.choose_spec.2.1)) I.lastFree).differentiableAt
    have hL : DiffContOnCl ℂ Lfun U := by
      refine ⟨fun w hw => (hLat w (subset_closure hw)).differentiableWithinAt, ?_⟩
      intro w hw
      exact (hLat w hw).continuousAt.continuousWithinAt
    have hZat : ∀ w ∈ closure U, DifferentiableAt ℂ Zfun w := by
      intro w hw
      simpa [Zfun, Lfun] using (hLat w hw).cexp
    have hZ : DiffContOnCl ℂ Zfun U := by
      refine ⟨fun w hw => (hZat w (subset_closure hw)).differentiableWithinAt, ?_⟩
      intro w hw
      exact (hZat w hw).continuousAt.continuousWithinAt
    have hnormCont : ContinuousOn I.normalizer (closure U) :=
      hnormalizerSmooth.continuousOn.mono hclPath
    have hfullAt (w : ℂ) (hw : w ∈ closure U) :
        ContDiffAt ℝ 1 (Hilbert16.Separation.fullCoupledValue G.coupled ()) w :=
      Hilbert16.Separation.contDiffOn_fullCoupledValue G.control () w (hclFull hw)
        (I.inWindow_of_leftEdge (hubLeft.le.trans (hpack w hw).2.1))
    have hfullCont : ContinuousOn (Hilbert16.Separation.fullCoupledValue G.coupled ())
        (closure U) :=
      fun w hw => (hfullAt w hw).continuousAt.continuousWithinAt
    have hfCont : ContinuousOn normalized (closure U) := hfullCont.mul hnormCont
    have hfC1 : ContDiffOn ℝ 1 normalized U := by
      have hfullSmooth : ContDiffOn ℝ 1 (Hilbert16.Separation.fullCoupledValue G.coupled ()) U :=
        fun w hw => (hfullAt w (subset_closure hw)).contDiffWithinAt
      have hnormSmooth := hnormalizerSmooth.mono hUpath
      simpa [normalized] using hfullSmooth.mul hnormSmooth
    have hreadyFarW : ∀ w ∈ closure U,
        G.control.far.threshold.Ready G.test.path w.re := by
      intro w hw
      exact I.far_ready () w.re (hubFar.trans (hpack w hw).2.1)
    have hreadyEnvW : ∀ w ∈ closure U, I.envelope.far.threshold.Ready G.test.path w.re := by
      intro w hw
      exact I.envelope_ready () w.re (hubEnv.trans (hpack w hw).2.1)
    have hreadyGrowthW : ∀ w ∈ closure U,
        I.growth.threshold.Ready G.test.path w.re := by
      intro w hw
      exact I.growth_ready () w.re (hubGrowth.trans (hpack w hw).2.1)
    have hspare : ∀ (cost u : ℝ),
        Real.exp (I.envelope.costConstant * Real.exp u) ≤ cost →
        Real.exp (-I.sourcePrecision * cost) ≤
          (I.sourcePrecision * I.envelope.costConstant)⁻¹ * Real.exp (-u) := by
      intro cost u hcost
      have ha : 0 < I.sourcePrecision := hprecPos
      have hc : 0 < I.envelope.costConstant := I.envelope.costConstant_positive
      have hUc : I.envelope.costConstant * Real.exp u ≤ cost := by
        linarith [Real.add_one_le_exp (I.envelope.costConstant * Real.exp u)]
      have hExp : I.sourcePrecision * I.envelope.costConstant * Real.exp u ≤
          Real.exp (I.sourcePrecision * cost) := by
        calc
          _ = I.sourcePrecision * (I.envelope.costConstant * Real.exp u) := by ring
          _ ≤ I.sourcePrecision * cost := mul_le_mul_of_nonneg_left hUc ha.le
          _ ≤ Real.exp (I.sourcePrecision * cost) := by
            linarith [Real.add_one_le_exp (I.sourcePrecision * cost)]
      have hinv := inv_anti₀ (mul_pos (mul_pos ha hc) (Real.exp_pos u)) hExp
      have hleftEq : Real.exp (-I.sourcePrecision * cost) =
          (Real.exp (I.sourcePrecision * cost))⁻¹ := by
        rw [show -I.sourcePrecision * cost = -(I.sourcePrecision * cost) by ring, Real.exp_neg]
      rw [hleftEq, Real.exp_neg]
      simpa only [mul_inv_rev, mul_comm] using hinv
    have honeLe : ∀ w ∈ U, ‖Hilbert16.Separation.pathDefect normalized w‖ ≤
        I.defectAmplitude * Real.exp (-w.re) := by
      intro w hw
      obtain ⟨-, -, -, sign, hcoupled, hpath, hvalueEq, -⟩ := hpack w (subset_closure hw)
      have hfar : G.control.far.threshold.Ready G.test.path w.re :=
        hreadyFarW w (subset_closure hw)
      have henvReady : I.envelope.far.threshold.Ready G.test.path w.re :=
        hreadyEnvW w (subset_closure hw)
      have hbounds : G.coupled.bounds.threshold.Ready G.test.path w.re :=
        G.control.far.packet_ready () w.re hfar
      have hfullDiff : DifferentiableAt ℝ
          (Hilbert16.Separation.fullCoupledValue G.coupled ()) w :=
        (hfullAt w (subset_closure hw)).differentiableAt (by norm_num)
      have hnormDiff : DifferentiableAt ℝ I.normalizer w :=
        ((hnormalizerAnalytic w hpath).differentiableAt).restrictScalars ℝ
      have hnormHol : DifferentiableAt ℂ I.normalizer w :=
        (hnormalizerAnalytic w hpath).differentiableAt
      have hdefectEq : Hilbert16.Separation.pathDefect normalized w =
          I.normalizer w * ∑ q, ((G.coupled.packet () sign).source q).value w := by
        have hmul := Hilbert16.Separation.pathDefect_mul hfullDiff hnormDiff
        have hzero := Hilbert16.Separation.pathDefect_eq_zero_of_differentiableAt hnormHol
        have hraw : Hilbert16.Separation.pathDefect
            (Hilbert16.Separation.fullCoupledValue G.coupled ()) w =
            ∑ q, ((G.coupled.packet () sign).source q).value w := by
          simpa [Hilbert16.Separation.pathDefect] using
            Hilbert16.Separation.fullCoupledValue_exact_defect G.control hcoupled
              (I.inWindow_of_leftEdge (hubLeft.le.trans (hpack w (subset_closure hw)).2.1))
        simpa [normalized, hzero, hraw, mul_zero, zero_add] using hmul
      have hterm : ∀ q, ‖I.normalizer w * ((G.coupled.packet () sign).source q).value w‖ ≤
          I.sourceAmplitude * Real.exp (-w.re) := by
        intro q
        by_cases hzero : ((G.coupled.packet () sign).source q).value w = 0
        · rw [hzero, mul_zero, norm_zero]
          exact mul_nonneg hsourceAmplitudeNonneg (Real.exp_pos _).le
        · have hroom := (G.coupled.packet () sign).source_in_band q hzero
          have hest := ((G.coupled.packet () sign).source q).estimate w hroom hbounds
          have hfac := I.sourceFactorBound sign q w hroom hfar hzero
          have hnormLe : ‖I.normalizer w‖ ≤
              Real.exp ((((G.coupled.packet () sign).source q).precision -
                I.sourcePrecision) * ((G.coupled.packet () sign).source q).cost w +
                I.sourceFactor) :=
            Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hfac
          have hprefLe : ((G.coupled.packet () sign).source q).prefactor ≤
              G.coupled.commonBound := G.coupled.source_prefactor () sign q
          have hcostNonneg : 0 ≤ ((G.coupled.packet () sign).source q).cost w :=
            (((G.coupled.packet () sign).source q).cost_positive w hroom hbounds hzero).le
          have hdouble := I.envelope.double_exponential () sign q w hcoupled henvReady hzero
          have htail := hspare _ w.re hdouble
          have htail' : Real.exp (-(I.sourcePrecision *
                ((G.coupled.packet () sign).source q).cost w)) ≤
              (I.sourcePrecision * I.envelope.costConstant)⁻¹ * Real.exp (-w.re) := by
            simpa only [neg_mul] using htail
          have hcombine : Real.exp ((((G.coupled.packet () sign).source q).precision -
                I.sourcePrecision) * ((G.coupled.packet () sign).source q).cost w +
                I.sourceFactor) * Real.exp (-(((G.coupled.packet () sign).source q).precision) *
                ((G.coupled.packet () sign).source q).cost w) =
              Real.exp (I.sourceFactor) *
                Real.exp (-(I.sourcePrecision *
                  ((G.coupled.packet () sign).source q).cost w)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc
            ‖I.normalizer w * ((G.coupled.packet () sign).source q).value w‖ =
                ‖I.normalizer w‖ * ‖((G.coupled.packet () sign).source q).value w‖ :=
              norm_mul _ _
            _ ≤ Real.exp ((((G.coupled.packet () sign).source q).precision -
                  I.sourcePrecision) * ((G.coupled.packet () sign).source q).cost w +
                  I.sourceFactor) *
                (((G.coupled.packet () sign).source q).prefactor *
                  Real.exp (-(((G.coupled.packet () sign).source q).precision) *
                    ((G.coupled.packet () sign).source q).cost w)) := by
              gcongr
            _ = ((G.coupled.packet () sign).source q).prefactor *
                (Real.exp I.sourceFactor *
                  Real.exp (-(I.sourcePrecision *
                    ((G.coupled.packet () sign).source q).cost w))) := by
              rw [← hcombine]
              ring
            _ ≤ G.coupled.commonBound * (Real.exp I.sourceFactor *
                  Real.exp (-(I.sourcePrecision *
                    ((G.coupled.packet () sign).source q).cost w))) :=
              mul_le_mul_of_nonneg_right hprefLe
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ ≤ G.coupled.commonBound * (Real.exp I.sourceFactor *
                  ((I.sourcePrecision * I.envelope.costConstant)⁻¹ * Real.exp (-w.re))) := by
              have hinner : Real.exp I.sourceFactor *
                    Real.exp (-(I.sourcePrecision *
                      ((G.coupled.packet () sign).source q).cost w)) ≤
                  Real.exp I.sourceFactor *
                    ((I.sourcePrecision * I.envelope.costConstant)⁻¹ * Real.exp (-w.re)) :=
                mul_le_mul_of_nonneg_left htail' (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left hinner G.coupled.commonBound_positive.le
            _ = I.sourceAmplitude * Real.exp (-w.re) := by
              rw [TerminalSourceInputs.sourceAmplitude]
              ring
      have hcount : ((G.coupled.packet () sign).sourceCount : ℝ) ≤ G.coupled.sourceCount :=
        Nat.cast_le.mpr (G.coupled.source_count () sign)
      calc
        ‖Hilbert16.Separation.pathDefect normalized w‖ =
            ‖I.normalizer w * ∑ q, ((G.coupled.packet () sign).source q).value w‖ := by
          rw [hdefectEq]
        _ = ‖∑ q, I.normalizer w * ((G.coupled.packet () sign).source q).value w‖ := by
          rw [Finset.mul_sum]
        _ ≤ ∑ q, ‖I.normalizer w * ((G.coupled.packet () sign).source q).value w‖ :=
          norm_sum_le _ _
        _ ≤ ∑ q, I.sourceAmplitude * Real.exp (-w.re) := Finset.sum_le_sum (fun q _ => hterm q)
        _ = ((G.coupled.packet () sign).sourceCount : ℝ) * I.sourceAmplitude *
            Real.exp (-w.re) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ ≤ I.defectAmplitude * Real.exp (-w.re) := by
          rw [TerminalSourceInputs.defectAmplitude]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcount hsourceAmplitudeNonneg) (Real.exp_pos _).le
    have hstripW : ∀ w ∈ U, ub < w.re ∧ w.im ∈ Set.Icc (-I.stripWidth) I.stripWidth := by
      intro w hw
      obtain ⟨hgood, hre⟩ := hw
      have hpred : geom.commonStart < w.re ∧
          ∀ sign, signedHeight sign w < (geom.room sign p).good w.re := by
        simpa only [Hilbert16.Separation.innerGoodDomain, mem_ofPred_eq] using hgood
      have hre' : ub < w.re := by simpa only [mem_ofPred_eq] using hre
      have him := Hilbert16.Separation.innerGood_im_bound geom p hpred.1
        (fun sign => (hpred.2 sign).le)
      have him' : |w.im| ≤ I.stripWidth := by
        simpa [TerminalSourceInputs.stripWidth] using him
      exact ⟨hre', abs_le.mp him'⟩
    have hcorrApply :=
      (Classical.choose_spec
          Hilbert16.Separation.exists_zeroExtendedPathDefect_correction_bound).2
        U normalized (-I.stripWidth) I.stripWidth ub I.defectAmplitude
        hUopen hfC1 (neg_le_self hstripNonneg) hdefectNonneg hstripW honeLe
    obtain ⟨-, hhol, hTcont, hTbound, -⟩ := hcorrApply
    let T : ℂ → ℂ := fun w => (Complex.I / 2) *
      Hilbert16.Separation.areaCauchyTransform
        (Hilbert16.Separation.zeroExtendedPathDefect U normalized) w
    have hTle : ∀ w, ‖T w‖ ≤ 1 := by
      intro w
      have hbound := hTbound w
      have hwidth : I.stripWidth - (-I.stripWidth) = 2 * I.stripWidth := by ring
      rw [hwidth] at hbound
      have hcoef : TerminalSourceInputs.correctionConstant * (1 + 2 * I.stripWidth) * I.defectAmplitude *
          Real.exp (-ub) ≤ 1 := by
        have hpos : 0 < max (TerminalSourceInputs.correctionConstant * (1 + 2 * I.stripWidth) *
            I.defectAmplitude) 1 :=
          lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hexpFloor : Real.exp I.correctionFloor =
            max (TerminalSourceInputs.correctionConstant * (1 + 2 * I.stripWidth) * I.defectAmplitude) 1 := by
          dsimp [TerminalSourceInputs.correctionFloor]
          rw [Real.exp_log hpos]
        have hprodLe : TerminalSourceInputs.correctionConstant * (1 + 2 * I.stripWidth) * I.defectAmplitude ≤
            Real.exp I.correctionFloor := by
          rw [hexpFloor]
          exact le_max_left _ _
        have hexpLe : Real.exp (-ub) ≤ Real.exp (-I.correctionFloor) :=
          Real.exp_le_exp.mpr (by linarith)
        calc
          TerminalSourceInputs.correctionConstant * (1 + 2 * I.stripWidth) * I.defectAmplitude * Real.exp (-ub) ≤
              Real.exp I.correctionFloor * Real.exp (-I.correctionFloor) := by
            exact mul_le_mul hprodLe hexpLe (Real.exp_pos _).le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
      exact hbound.trans hcoef
    let hfun : ℂ → ℂ := fun w => normalized w - T w
    have hh : DiffContOnCl ℂ hfun U :=
      ⟨by simpa [hfun, T] using hhol, hfCont.sub hTcont.continuousOn⟩
    have hmonoReady : ∀ w ∈ closure U,
        ‖hfun w‖ ≤ Real.exp (I.growthSlope * (Zfun w).re +
          (I.growthSlope * G.test.path.enteringExceptional p + 1)) := by
      intro w hw
      obtain ⟨hstart, hwub, hgoods, sign, hcoupled, -, hvalueEq, hrateEq⟩ := hpack w hw
      have hgrow := I.growth.growth () sign w (hubBack.trans hwub) hcoupled
        (hreadyGrowthW w hw)
      rw [hrateEq] at hgrow
      have hlog : logPlusNorm ((G.coupled.packet () sign).value w) ≤
          I.growth.constant * (Zfun w).re +
            I.growth.constant * G.test.path.enteringExceptional p := by
        simpa [Zfun, Lfun] using hgrow
      have hvalueLe : ‖(G.coupled.packet () sign).value w‖ ≤
          Real.exp (I.growth.constant * (Zfun w).re +
            I.growth.constant * G.test.path.enteringExceptional p) :=
        Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hlog
      have hangleW := I.barrier () w (hubAngle.trans (hpack w hw).2.1) hgoods
      have hreNonneg : 0 ≤ (Zfun w).re := by linarith [hangleW.2.2.2]
      have hnormLe : ‖I.normalizer w‖ ≤ Real.exp (|a| * (Zfun w).re) := by
        rw [hnormAbs]
        unfold Zfun Lfun
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self a)
          (by simpa [Zfun, Lfun] using hreNonneg))
      have hsplit : ‖normalized w‖ ≤ Real.exp (I.growthSlope * (Zfun w).re +
          I.growth.constant * G.test.path.enteringExceptional p) := by
        have hprod : ‖normalized w‖ =
            ‖(G.coupled.packet () sign).value w‖ * ‖I.normalizer w‖ := by
          unfold normalized
          rw [hvalueEq, norm_mul]
        rw [hprod]
        calc
          ‖(G.coupled.packet () sign).value w‖ * ‖I.normalizer w‖ ≤
              Real.exp (I.growth.constant * (Zfun w).re +
                I.growth.constant * G.test.path.enteringExceptional p) *
              Real.exp (|a| * (Zfun w).re) :=
            mul_le_mul hvalueLe hnormLe (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (I.growthSlope * (Zfun w).re +
              I.growth.constant * G.test.path.enteringExceptional p) := by
            rw [← Real.exp_add, TerminalSourceInputs.growthSlope]
            ring_nf
      have hE : 0 ≤ G.test.path.enteringExceptional p :=
        Hilbert16.Separation.enteringExceptional_nonneg G.test.path p
      have hnn : 0 ≤ I.growthSlope * (Zfun w).re +
          I.growth.constant * G.test.path.enteringExceptional p := by
        have hconstLe : 0 ≤ I.growth.constant := I.growth.constant_positive.le
        positivity
      calc
        ‖hfun w‖ ≤ ‖normalized w‖ + ‖T w‖ := by
          simpa [hfun] using norm_sub_le (normalized w) (T w)
        _ ≤ Real.exp (I.growthSlope * (Zfun w).re +
            I.growth.constant * G.test.path.enteringExceptional p) + 1 := by
          linarith [hsplit, hTle w]
        _ ≤ Real.exp (I.growthSlope * (Zfun w).re +
            I.growth.constant * G.test.path.enteringExceptional p + 1) :=
          Hilbert16.Separation.exp_add_one_le_exp_add_one hnn
        _ ≤ Real.exp (I.growthSlope * (Zfun w).re +
            (I.growthSlope * G.test.path.enteringExceptional p + 1)) := by
          apply Real.exp_le_exp.mpr
          have hconstLe : I.growth.constant ≤ I.growthSlope := by
            rw [TerminalSourceInputs.growthSlope]
            exact le_add_of_nonneg_right (abs_nonneg a)
          have hmul := mul_le_mul_of_nonneg_right hconstLe hE
          linarith
    let fref : ℝ → ℝ := G.test.path.referenceLog p
    set fb : ℝ := fref ub with hfb
    have hfbPos : 1 < fb := by
      rw [hfb]
      exact geom.reference_positive true p p ub (by rw [geom.common_start]; exact hubStart)
    have hfront : ∀ w ∈ frontier U, ‖hfun w‖ ≤ Real.exp barrierLevel ∨
        (w.re = ub ∧ ‖hfun w‖ ≤ Real.exp (safeCoefficient * Real.exp fb)) := by
      intro w hw
      have hwcl : w ∈ closure U := frontier_subset_closure hw
      by_cases hlatw : ∃ sign, signedHeight sign w = (geom.room sign p).good w.re
      · left
        obtain ⟨sign, hsign⟩ := hlatw
        obtain ⟨hstart, hwub, -, -⟩ := hpack w hwcl
        have hroomStart : (geom.room sign p).start < w.re := by
          rw [geom.common_start]
          exact hstart
        have hord := (geom.room sign p).ordered w.re hroomStart
        have hcw := (geom.room sign p).collar_positive w.re hroomStart
        have hsw := (geom.room sign p).side_positive w.re hroomStart
        have hgoodLower : (geom.room sign p).lower w.re < signedHeight sign w := by
          rw [hsign]
          linarith [hord.1, hcw]
        have hgoodSide : signedHeight sign w < (geom.room sign p).side w.re := by
          rw [hsign]
          linarith [hord.2.1, hcw, hsw]
        have hgoodUpper : signedHeight sign w < (geom.room sign p).upper w.re := by
          rw [hsign]
          linarith [hord.2.2, hsw, hgoodSide]
        have hroomp : w ∈ (geom.room sign p).domain := by
          unfold BandRoom.domain
          simpa only [mem_ofPred_eq] using ⟨hroomStart, hgoodLower, hgoodUpper⟩
        have hcoupledSign : w ∈ coupledDomain geom sign p := by
          refine ⟨p, le_rfl, hroomp, ?_⟩
          have hnot : ¬ p < p := lt_irrefl p
          rw [if_neg hnot]
          exact hgoodSide
        have hroomN : w ∈ (I.narrowing.geometry.room sign p).domain := by
          change w ∈ (terminalNarrowRoom G.test.geometry p sign p).domain
          rw [terminalNarrowRoom_domain]
          exact hroomp
        have hgoodEq : (I.narrowing.geometry.room sign p).good w.re =
            (geom.room sign p).good w.re := by
          change (terminalNarrowRoom G.test.geometry p sign p).good w.re = _
          exact congrFun (terminalNarrowRoom_good G.test.geometry p sign p) w.re
        have hwidthPos : 0 < (I.narrowing.geometry.room sign p).collarWidth w.re :=
          (I.narrowing.geometry.room sign p).collar_positive w.re (by
            change (terminalNarrowRoom G.test.geometry p sign p).start < w.re
            rw [terminalNarrowRoom_start, geom.common_start]
            exact hstart)
        have hcollarN : w ∈ (I.narrowing.geometry.room sign p).collar := by
          refine ⟨hroomN, ?_⟩
          rw [hgoodEq, hsign, sub_self, abs_zero]
          exact hwidthPos
        have hvalueBound := I.collar_bound sign w hcollarN (hubLeft.trans_le hwub)
        have hnormValue : normalized w = I.value sign w := by
          simp only [normalized, TerminalSourceInputs.value]
          rw [Hilbert16.Separation.fullCoupledValue_eqOn G.control () sign hcoupledSign]
        calc
          ‖hfun w‖ ≤ ‖normalized w‖ + ‖T w‖ := by
            simpa [hfun] using norm_sub_le (normalized w) (T w)
          _ ≤ collarBound + 1 := by
            rw [hnormValue]
            linarith [hvalueBound, hTle w, hcollarBound]
          _ ≤ Real.exp barrierLevel := by
            rw [hbarrierLevel]
            calc
              collarBound + 1 ≤ Real.exp collarBound := Real.add_one_le_exp collarBound
              _ ≤ Real.exp (collarBound + 1) :=
                Real.exp_le_exp.mpr (by linarith)
      · right
        have hwre : w.re = ub := by
          rcases hfrU w hw with hre | ⟨sign, hsign⟩
          · exact hre
          · exact absurd ⟨sign, hsign⟩ hlatw
        refine ⟨hwre, ?_⟩
        obtain ⟨hstart, -, hgoods, sign, hcoupled, -, hvalueEq, hrateEq⟩ := hpack w hwcl
        have hsafeBound := hsafe sign w hcoupled hwre (hreadyGrowthW w hwcl)
        rw [hrateEq] at hsafeBound
        have hlog : logPlusNorm ((G.coupled.packet () sign).value w) ≤
            I.growth.constant * (Zfun w).re := by
          simpa [Zfun, Lfun] using hsafeBound
        have hvalueLe : ‖(G.coupled.packet () sign).value w‖ ≤
            Real.exp (I.growth.constant * (Zfun w).re) :=
          Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hlog
        have hangleW := I.barrier () w (hubAngle.trans (hpack w hwcl).2.1) hgoods
        have hreNonneg : 0 ≤ (Zfun w).re := by linarith [hangleW.2.2.2]
        have hnormLe : ‖I.normalizer w‖ ≤ Real.exp (|a| * (Zfun w).re) := by
          rw [hnormAbs]
          unfold Zfun Lfun
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self a)
            (by simpa [Zfun, Lfun] using hreNonneg))
        have hprod : ‖normalized w‖ ≤ Real.exp (I.growthSlope * (Zfun w).re) := by
          unfold normalized
          rw [hvalueEq, norm_mul]
          calc
            ‖(G.coupled.packet () sign).value w‖ * ‖I.normalizer w‖ ≤
                Real.exp (I.growth.constant * (Zfun w).re) *
                  Real.exp (|a| * (Zfun w).re) :=
              mul_le_mul hvalueLe hnormLe (norm_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (I.growthSlope * (Zfun w).re) := by
              rw [← Real.exp_add, TerminalSourceInputs.growthSlope]
              ring_nf
        have hnn : 0 ≤ I.growthSlope * (Zfun w).re := by
          have := hreNonneg
          have := hgrowthSlopePos.le
          positivity
        have hZle : (Zfun w).re ≤ Real.exp (fb + 1) := by
          have hRe : (Lfun w).re ≤ fref ub + 1 := by
            have hineq := (abs_le.mp hangleW.2.1).2
            rw [hwre] at hineq
            linarith
          calc
            (Zfun w).re ≤ ‖Zfun w‖ := Complex.re_le_norm _
            _ = Real.exp (Lfun w).re := by
              unfold Zfun
              rw [Complex.norm_exp]
            _ ≤ Real.exp (fref ub + 1) := Real.exp_le_exp.mpr hRe
            _ = Real.exp (fb + 1) := by rw [hfb]
        have heThree : Real.exp (fb + 1) ≤ 3 * Real.exp fb := by
          rw [Real.exp_add]
          have := Real.exp_one_lt_three
          have := Real.exp_pos fb
          nlinarith
        have honeExp : 1 ≤ Real.exp fb := Real.one_le_exp (by linarith)
        calc
          ‖hfun w‖ ≤ ‖normalized w‖ + ‖T w‖ := by
            simpa [hfun] using norm_sub_le (normalized w) (T w)
          _ ≤ Real.exp (I.growthSlope * (Zfun w).re) + 1 := by
            linarith [hprod, hTle w]
          _ ≤ Real.exp (I.growthSlope * (Zfun w).re + 1) :=
            Hilbert16.Separation.exp_add_one_le_exp_add_one hnn
          _ ≤ Real.exp (safeCoefficient * Real.exp fb) := by
            apply Real.exp_le_exp.mpr
            rw [hsafeCoefficient]
            have hKZ : I.growthSlope * (Zfun w).re ≤
                I.growthSlope * (3 * Real.exp fb) :=
              mul_le_mul_of_nonneg_left (hZle.trans heThree) hgrowthSlopePos.le
            nlinarith [hKZ, honeExp, hgrowthSlopePos.le]
    have hz₀U : z₀ ∈ U := by
      refine ⟨hz₀, ?_⟩
      have hlt : ub < z₀.re := by linarith [hubTarget, I.backShift_nonneg]
      simpa only [mem_ofPred_eq] using hlt
    have hmono : MonotoneOn fref (Set.Ici ub) :=
      (Hilbert16.Separation.referenceLog_strictMonoOn geom p).monotoneOn.mono
        (fun x hx => lt_of_lt_of_le hubStart hx)
    have hmax := Hilbert16.Separation.norm_le_of_two_barriers (f := fref) (fb := fb)
      (B := geom.constant ^ 2)
      (c := I.growthSlope * G.test.path.enteringExceptional p + 1)
      hh hZ hL hbarrierNonneg hsafeCoefficientPos.le hgrowthSlopePos.le I.barrierRate_pos
      (fun w hw => (hpack w hw).2.1)
      (fun w _ => rfl)
      (fun w hw => (I.barrier () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).1)
      (fun w hw => (I.barrier () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).2.1)
      hmono rfl
      (fun w hw => (I.barrier () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).2.2.1)
      (fun w hw => by
        have hlow := (I.barrier () w (hubAngle.trans (hpack w hw).2.1)
          (hpack w hw).2.2.1).2.2.2
        linarith)
      (fun w hw => Hilbert16.Separation.innerGood_im_bound geom p
        (lt_of_lt_of_le hubStart (hpack w hw).2.1) (hpack w hw).2.2.1)
      hmonoReady hfront hz₀U
    have hz₀cl : z₀ ∈ closure U := subset_closure hz₀U
    have hgoods₀ := (hpack z₀ hz₀cl).2.2.1
    have hangle₀ := I.barrier () z₀ (hubAngle.trans (hpack z₀ hz₀cl).2.1) hgoods₀
    have hfz : 3 * fb ≤ fref z₀.re := by
      have hstep := I.back () ub z₀.re hubStart hubStep
      simpa [fref, hfb] using hstep
    have hleftDrop : 4 * safeCoefficient * Real.exp (3 / 2 * fb) *
        Real.exp (-(Lfun z₀).re / 2) ≤ 8 * safeCoefficient := by
      have hReLow : fref z₀.re - 1 ≤ (Lfun z₀).re := by
        have hineq := (abs_le.mp hangle₀.2.1).1
        linarith
      have hsum : 3 / 2 * fb + -(Lfun z₀).re / 2 ≤ 1 / 2 := by linarith
      have hpair : Real.exp (3 / 2 * fb) * Real.exp (-(Lfun z₀).re / 2) ≤ 2 := by
        rw [← Real.exp_add]
        calc
          Real.exp (3 / 2 * fb + -(Lfun z₀).re / 2) ≤ Real.exp (1 / 2) :=
            Real.exp_le_exp.mpr hsum
          _ ≤ 2 := by
            have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
              rw [← Real.exp_add]
              norm_num
            have := Real.exp_one_lt_three
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc
        4 * safeCoefficient * Real.exp (3 / 2 * fb) * Real.exp (-(Lfun z₀).re / 2) =
            4 * safeCoefficient *
              (Real.exp (3 / 2 * fb) * Real.exp (-(Lfun z₀).re / 2)) := by ring
        _ ≤ 4 * safeCoefficient * 2 :=
          mul_le_mul_of_nonneg_left hpair (by linarith)
        _ = 8 * safeCoefficient := by ring
    have hhBound : ‖hfun z₀‖ ≤ Real.exp (barrierLevel + 8 * safeCoefficient) :=
      hmax.trans (Real.exp_le_exp.mpr (by linarith))
    have hfinal : ‖normalized z₀‖ ≤
        Real.exp (I.terminalConstant + I.coefficientBound + 1 +
          8 * (4 * I.growthSlope + 1)) + 1 := by
      calc
        ‖normalized z₀‖ = ‖hfun z₀ + T z₀‖ := by simp [hfun]
        _ ≤ ‖hfun z₀‖ + ‖T z₀‖ := norm_add_le _ _
        _ ≤ Real.exp (barrierLevel + 8 * safeCoefficient) + 1 := by
          linarith [hhBound, hTle z₀]
        _ = Real.exp (I.terminalConstant + I.coefficientBound + 1 +
              8 * (4 * I.growthSlope + 1)) + 1 := by
          rw [hbarrierLevel, hcollarBound, hsafeCoefficient]
    simpa only [normalized] using hfinal
  exact hInnerBound z₀ hz₀ hleft

end TerminalSourceInputs

end Hilbert16.ZeroTargets

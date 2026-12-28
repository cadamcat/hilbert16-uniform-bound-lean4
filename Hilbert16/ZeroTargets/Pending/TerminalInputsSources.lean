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
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The terminal sources

The coupled sources times the normalizer, with the precision of the inputs: at every far-ready point
of a source the cutoff conditions hold, so the source decay absorbs the normalizer.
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

private theorem exists_newSources_precision_pos (I : TerminalSourceInputs G a last) :
    0 < I.sourcePrecision := by
  have hmargin : 0 < I.marginLower := by
    dsimp only [TerminalSourceInputs.marginLower]
    exact div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num)
  have hgap : 0 < I.globalGap := by
    have hmin : ∀ sign : Bool, 0 < (I.positiveGaps sign).min'
        ⟨I.budget sign - a, Finset.mem_insert_self _ _⟩ := by
      intro sign
      have hmem := Finset.min'_mem (I.positiveGaps sign)
        ⟨I.budget sign - a, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hmem with heq | hgap
      · rw [heq]
        linarith [I.budget_gt sign]
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hgap
        rw [← heq]
        exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
    dsimp only [TerminalSourceInputs.globalGap]
    exact lt_min (hmin true) (hmin false)
  dsimp only [TerminalSourceInputs.sourcePrecision]
  exact lt_min (div_pos G.coupled.sourcePrecision_positive (by norm_num))
    (div_pos (mul_pos hgap hmargin) (by norm_num))

/-- The terminal sources: the old sources times the normalizer.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem exists_newSources (I : TerminalSourceInputs G a last) :
    ∃ src : ∀ (sign : Bool) (q : Fin (G.coupled.packet () sign).sourceCount),
      PacketSource (G.evaluation ()) sign ((G.coupled.packet () sign).sourceBand q)
        G.control.far.threshold,
      ∀ sign q, (src sign q).mechanism = (I.oldSource sign q).mechanism ∧
        (src sign q).value = (fun z => I.normalizer z * (I.oldSource sign q).value z) ∧
        (src sign q).cost = (I.oldSource sign q).cost ∧
        (src sign q).precision = I.sourcePrecision ∧
        (src sign q).prefactor = (I.oldSource sign q).prefactor * Real.exp I.sourceFactor := by
  classical
  have hprecisionPos : 0 < I.sourcePrecision := I.exists_newSources_precision_pos
  have hprecisionHalf : I.sourcePrecision ≤ G.coupled.sourcePrecision / 2 := by
    dsimp only [TerminalSourceInputs.sourcePrecision]
    exact min_le_left _ _
  have hsourceBelow : ∀ sign q, I.sourcePrecision ≤ (I.oldSource sign q).precision := by
    intro sign q
    have hcommon := G.coupled.source_precision () sign q
    have hhalf : I.sourcePrecision ≤ G.coupled.sourcePrecision := by linarith
    exact hhalf.trans (by
      simpa [TerminalSourceInputs.oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
        using hcommon)
  have hsourceFactorBound : ∀ sign q z,
      z ∈ (G.test.geometry.room sign ((G.coupled.packet () sign).sourceBand q)).domain →
      G.control.far.threshold.Ready G.test.path z.re →
      (I.oldSource sign q).value z ≠ 0 →
        logPlusNorm (I.normalizer z) ≤
          ((I.oldSource sign q).precision - I.sourcePrecision) * (I.oldSource sign q).cost z +
            I.sourceFactor := by
    intro sign q z hz hready hnz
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
    have hsourcePrecisionCommon :
        G.coupled.sourcePrecision ≤ (I.oldSource sign q).precision := by
      simpa [TerminalSourceInputs.oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
        G.coupled.source_precision () sign q
    have hcostLowerCommon :
        G.coupled.sourcePrecision ≤ (I.oldSource sign q).costLower := by
      simpa [TerminalSourceInputs.oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
        G.coupled.source_cost () sign q
    have htargetHalf : I.sourcePrecision ≤ G.coupled.sourcePrecision / 2 := hprecisionHalf
    have hprecisionRemainder : G.coupled.sourcePrecision / 2 ≤
        (I.oldSource sign q).precision - I.sourcePrecision := by
      linarith
    have hprecisionRemainderNonneg :
        0 ≤ (I.oldSource sign q).precision - I.sourcePrecision := by
      linarith
    have hcostLowerNonneg : 0 ≤ (I.oldSource sign q).costLower :=
      (I.oldSource sign q).costLower_positive.le
    obtain ⟨herr, herrCut, himCut, hgapCut, hantiCut, hdomCut⟩ :=
      I.source_points sign q z hz hready hnz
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
            G.coupled.sourcePrecision ^ 2 * (|a| / (2 * (1 + |a|))) := by ring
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
            Complex.exp ((a : ℂ) * (G.test.geometry.determination sign t).scale p z) := by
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
                    ((I.oldSource sign q).costLower * G.test.path.joinCost t z.re) := by
                  ring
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
  refine ⟨fun sign q => Classical.choose (terminalPacketSource_retainPrecision_addConstant
    (I.oldSource sign q) I.normalizer I.sourcePrecision I.sourceFactor hprecisionPos
    (hsourceBelow sign q) (hsourceFactorBound sign q)), ?_⟩
  intro sign q
  obtain ⟨hmech, hvalue, hcost, _hcostLower, hprec, hpref⟩ :=
    Classical.choose_spec (terminalPacketSource_retainPrecision_addConstant
      (I.oldSource sign q) I.normalizer I.sourcePrecision I.sourceFactor hprecisionPos
      (hsourceBelow sign q) (hsourceFactorBound sign q))
  exact ⟨hmech, hvalue, hcost, hprec, hpref⟩

end TerminalSourceInputs

end Hilbert16.ZeroTargets

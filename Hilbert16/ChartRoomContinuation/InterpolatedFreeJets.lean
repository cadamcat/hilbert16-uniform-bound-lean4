import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.RealBoundaryChain
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealCapJets
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
import Hilbert16.Separation.BlockBoundary
import Hilbert16.Separation.BoundaryFreeIdentity
import Hilbert16.Separation.FreeGapPaths
/-! # Real jets at a retained free chart node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Each free-node formula transfers finite real jet control from the
later logarithms on a fixed path. The eventual bounds for the cap use
its original positive input and tuning.
Source: `02-flags.tex:288–336,366–385,409–465`. -/
theorem interpolatedPath_free_jets
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    (rules : FollowsFreeRules P) {N : ℕ} (l : Fin k)
    (later : ∀ j, F.freeNode l < j → ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧
      ∀ᶠ u in atTop, JetsAt N K p (P.referenceLog j) u) :
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop, JetsAt N K p (P.referenceLog (F.freeNode l)) u := by
  obtain ⟨A, q, B, tuning, allRules⟩ := rules
  have rule := allRules l
  have smooth (j : Fin m) : Smooth (P.referenceLog j) := fun r =>
    (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  have logsPositive (j : Fin m) : ∀ᶠ u in atTop, 1 ≤ P.referenceLog j u :=
    (G.reference_diverges j).eventually_ge_atTop 1
  have after := eventually_gt_atTop P.start
  rcases rule with ⟨_, formula⟩ | ⟨next, adjacent, step⟩ |
    ⟨length, chain, terminal, lengthPos, first, last, links, inputPos, _, formula⟩
  · have eq (u : ℝ) (hu : P.start < u) : P.referenceLog (F.freeNode l) u = expGap 1 0 u := by
      rw [P.free_agreement l u hu, (formula u).1, ← Complex.ofReal_exp, Complex.ofReal_re]
      simp [expGap]
    exact ⟨1, 0, zero_le_one, after.mono fun u hu =>
      JetsAt.congr eq hu (JetsAt.of_expGap one_pos)⟩
  · have nextLater : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
    obtain ⟨K, p, nonneg, nextJets⟩ := later (F.freeNode next) nextLater
    rcases step with ⟨noCap, _, _, _⟩ | ⟨d, child, owner, _, _, _, _, _, _, _⟩
    · let gap (v : ℝ) := P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode next) v
      have gapSmooth : Smooth gap := (smooth _).sub (smooth _)
      have eq (u : ℝ) (_ : P.start < u) :
          P.referenceLog (F.freeNode l) u = P.referenceLog (F.freeNode next) u + gap u := by
        dsimp [gap]
        ring
      refine ⟨K + 1, max p 0, add_nonneg nonneg zero_le_one, ?_⟩
      filter_upwards [after, nextJets, logsPositive (F.freeNode next),
        (G.gap_diverges _ _ nextLater).eventually_ge_atTop 1] with u hu jets nextPos gapPos
      have control := globalFreeNodeRule_uncapped_reference_controls A q P B tuning l next
        adjacent noCap (allRules l) u hu
      exact JetsAt.congr eq hu (jets.add (control.2.2.2 N) nextPos gapPos (smooth _) gapSmooth)
    · let x := capInput (gapAt A q (F.freeNode l) (F.freeNode next))
        (tuning l * A.scale q (F.freeNode child))
      let f := P.referenceLog (F.freeNode child)
      let gap := capFun x P.anchor (tuning l) f
      have capped := rule_capped (globalFreeNodeRule_on_domain (allRules l)) adjacent owner
      have xPositive : 0 < x := capped.input_pos
      have tuningPositive : 0 < tuning l := capped.tuning_pos
      have gapSmooth : Smooth gap := capFun_smooth xPositive tuningPositive (smooth _)
      have eq (u : ℝ) (hu : P.start < u) :
          P.referenceLog (F.freeNode l) u = P.referenceLog (F.freeNode next) u + gap u := by
        have h : P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u = gap u :=
          (globalFreeNodeRule_capped_reference_estimates A q P B tuning l next child adjacent d
            owner (allRules l) u hu).1
        linarith
      obtain ⟨Kc, pc, nonnegC, childJets⟩ := later (F.freeNode child) owner.2.2.1
      have bigInput : Tendsto (expGap x P.anchor) atTop atTop := by
        have clock : Tendsto (fun u : ℝ => u + -P.anchor) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_id
        change Tendsto (fun u : ℝ => x * Real.exp (u - P.anchor)) atTop atTop
        simpa only [sub_eq_add_neg, Function.comp_def] using
          (Real.tendsto_exp_atTop.comp clock).const_mul_atTop xPositive
      have floor : ∀ᶠ u in atTop, Real.exp (-(f u) / 4) ≤ tuning l := by
        filter_upwards [(G.reference_diverges (F.freeNode child)).eventually_ge_atTop
          (-4 * Real.log (tuning l))] with u hu
        rw [← Real.exp_log tuningPositive]
        apply Real.exp_le_exp.mpr
        change -4 * Real.log (tuning l) ≤ f u at hu
        linarith
      refine ⟨K + capJetConst N Kc pc, max p ((pc + 1) * N * N),
        add_nonneg nonneg (capJetConst_nonneg N nonnegC pc), ?_⟩
      filter_upwards [after, nextJets, childJets, logsPositive (F.freeNode next),
        logsPositive (F.freeNode child), bigInput.eventually_ge_atTop 2, floor,
        (G.gap_diverges _ _ nextLater).eventually_ge_atTop 1] with
        u hu nj cj np cp large floorAt gapAtLeast
      have gj := JetsAt.cap xPositive tuningPositive (smooth (F.freeNode child))
        cj nonnegC cp large floorAt
      have gp : 1 ≤ gap u := by
        rw [eq u hu, add_sub_cancel_left] at gapAtLeast
        exact gapAtLeast
      exact JetsAt.congr eq hu (nj.add gj np gp (smooth _) gapSmooth)
  · have chainMono : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun j => (links j).2.1
    have terminalLater : F.freeNode l < F.freeNode terminal := by
      have start : F.freeNode l < chain 0 := Fin.lt_def.mpr (by omega)
      rw [← last]
      exact start.trans_le (chainMono.monotone (Fin.zero_le _))
    obtain ⟨K, p, nonneg, terminalJets⟩ := later (F.freeNode terminal) terminalLater
    let f := P.referenceLog (F.freeNode terminal)
    let top := levelFun length (fun u => 2 * f u)
    let x := Real.log (A.scale q (F.freeNode l)) -
      ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
    have topSmooth : Smooth top := levelFun_smooth ((smooth _).const_mul 2) length
    have eq (u : ℝ) (hu : P.start < u) :
        P.referenceLog (F.freeNode l) u = top u ^ 2 + expGap x P.anchor u := by
      have real : P.referenceLog (F.freeNode l) u = towerFun length f u + expGap x P.anchor u :=
        (Hilbert16.Separation.boundary_free_reference_and_rate P l terminal (length - 1) x
          (fun z _ => formula z) hu).1
      rw [towerFun_eq lengthPos] at real
      exact real
    let Kt := (levelConst N length (K, p)).1
    let pt := (levelConst N length (K, p)).2
    have KtNonneg : 0 ≤ Kt := levelConst_nonneg N length nonneg
    refine ⟨2 ^ N * ((Kt + 1) * (Kt + 1)) + 1, pt + pt, by positivity, ?_⟩
    filter_upwards [after, terminalJets, logsPositive (F.freeNode terminal)] with u hu tj tp
    have base : 1 ≤ 2 * f u := by change 1 ≤ f u at tp; linarith
    have topPositive : 1 ≤ top u := base.trans (le_levelFun (fun v => 2 * f v) length u)
    have jtop : JetsAt N Kt pt top u :=
      (tj.const_mul_of_one_le (by norm_num) tp).levelFun base ((smooth _).const_mul 2) nonneg length
    have sqJets : JetsAt N (2 ^ N * ((Kt + 1) * (Kt + 1))) (pt + pt) (fun v => top v ^ 2) u := by
      simpa only [pow_two] using jtop.mul jtop topPositive topPositive topSmooth topSmooth KtNonneg KtNonneg
    exact JetsAt.congr eq hu (sqJets.add_expGap (by nlinarith)
      (fun r => (topSmooth r).pow 2) inputPos)

#print axioms interpolatedPath_free_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly

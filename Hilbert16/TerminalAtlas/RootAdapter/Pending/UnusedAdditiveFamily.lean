import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalPlanRoom
import Hilbert16.AdditiveA.Pending.PrefixValueLast
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AdditivePlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AdditivePrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedSupportContinuation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Additive charts do not use an inserted node

The prefix value at an inserted node is the prefix value of its zero child.
At the last node it reads only the ordinary input, on the ball of the ordinary
radius, and its germ is the terminal coefficient.
Source: `06-additive.tex:1209–1748`, `04-calculus.tex:95–109,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Refinement Hilbert16.RawPackets Hilbert16.FlagSequences Hilbert16.PacketCalculus
open scoped Topology
open private additivePrefixValue_last_of_ordinary analyticAt_append_one from
  Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalPlanRoom

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {R : PrimitiveRetest A A'}

private theorem ordinary_append_one (w : ComplexSpace n) :
    complexOrdinaryPart (Fin.append w (fun _ : Fin k => (1 : ℂ))) = w := by
  funext i
  simp [complexOrdinaryPart]

/-- An additive chart does not use an inserted node.
Source: `06-additive.tex:1209–1748`, `04-calculus.tex:95–109,1107–1137`. -/
theorem additive_unusedFamily (rows : AdditiveRows hmodel A A' R.oldNode) (X : AdditiveChargeData K model)
    (word : List (Fin a)) {j : Fin M} (fresh : j ∉ range R.oldNode) :
    UnusedFamily (canonicalAdditiveChartDispersal hmodel X A' word).core.coefficientFamily
      (Metric.ball (complexify b') (additiveOrdRadius X A')) j := by
  classical
  let core := (canonicalAdditiveChartDispersal hmodel X A' word).core
  let pd := additivePrefixData_mk hmodel X A' word
  have value (sign : Bool) (label : PacketLabel M) (r : (core.raw sign label).Representative) (x : ComplexSpace (N + L)) :
      (core.raw sign label).value r x = additiveRawFun hmodel X A' word sign label x :=
    congrFun (additiveRawAt_value hmodel X A' word sign label r) x
  have noLead : (additiveOuterLeadNode hmodel A').val ≠ j.val := fun same =>
    fresh ⟨additiveOuterLeadNode hmodel A,rows.lead.symm.trans (Fin.ext same)⟩
  have parentRoot (positive : 0 < j.val) : (j.castSucc : Fin (M + 1)) ≠ 0 := fun eq => positive.ne' (congrArg Fin.val eq)
  have parentLast : (j.castSucc : Fin (M + 1)) ≠ Fin.last M := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have childRoot (α : Space j.val) : (PacketLabel.child j α 0).1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
  have late_parent (sign : Bool) (α : Space j.val) (late : (additiveOuterLeadNode hmodel A').val < j.val)
      (present : ¬ labelAbsent_local (additiveTree X A' word pd) sign ⟨j.castSucc,α⟩) :
      additiveRawFun hmodel X A' word sign ⟨j.castSucc,α⟩ =
        additivePrefixValue hmodel X A' word sign j.val j.isLt.le α := by
    unfold additiveRawFun
    rw [ite_eq_right (parentRoot ((Nat.zero_le _).trans_lt late)),ite_eq_right present,dite_eq_right parentLast,
      ite_eq_right (show ¬ (⟨j.castSucc,α⟩ : PacketLabel M).1.val ≤ _ from not_le_of_gt late)]
    rfl
  refine UnusedFamily.of_support core (additiveATerminalArray X.terminal A' word) pd.shifts pd.shifts_prefixLeftFinite rfl
    (fun sign => additive_support_nonempty X word sign)
    (fun sign ν member => support_zero_at_inserted (additive_support_image rows X word sign) member fresh)
    (fun sign α positive (absent : labelAbsent_local (additiveTree X A' word pd) sign ⟨j.castSucc,α⟩) r x _ => ?_)
    (fun later sign α (childPresent : ¬ labelAbsent_local (additiveTree X A' word pd) sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent_local (additiveTree X A' word pd) sign ⟨j.castSucc,α⟩) r s x _ _ _ => ?_)
    (fun final sign α (childPresent : ¬ labelAbsent_local (additiveTree X A' word pd) sign (PacketLabel.child j α 0))
      (parentPresent : 0 < j.val → ¬ labelAbsent_local (additiveTree X A' word pd) sign ⟨j.castSucc,α⟩) => ?_)
  · refine (value sign _ r x).trans ?_
    unfold additiveRawFun
    rw [ite_eq_right (parentRoot positive),ite_eq_left absent]
  · refine (value sign _ s x).trans (Eq.trans ?_ (value sign _ r x).symm)
    have childLast : (PacketLabel.child j α 0).1 ≠ Fin.last M := fun eq => later.ne (congrArg Fin.val eq)
    by_cases late : (additiveOuterLeadNode hmodel A').val < j.val
    · rw [late_parent sign α late (parentPresent ((Nat.zero_le _).trans_lt late))]
      unfold additiveRawFun
      have childLate : ¬ (PacketLabel.child j α 0).1.val ≤ (additiveOuterLeadNode hmodel A').val :=
        not_le_of_gt (late.trans (Nat.lt_succ_self _))
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_right childLate]
      exact additivePrefixValue_snoc_zero rows X fresh word sign α x
    · have childEarly : (PacketLabel.child j α 0).1.val ≤ (additiveOuterLeadNode hmodel A').val := by
        change j.val + 1 ≤ (additiveOuterLeadNode hmodel A').val
        omega
      have parentEarly : (⟨j.castSucc,α⟩ : PacketLabel M).1.val ≤ (additiveOuterLeadNode hmodel A').val := le_of_not_gt late
      unfold additiveRawFun
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_right childLast,ite_eq_left childEarly]
      by_cases positive : 0 < j.val
      · rw [ite_eq_right (parentRoot positive),ite_eq_right (parentPresent positive),dite_eq_right parentLast,
          ite_eq_left parentEarly]
      · rw [ite_eq_left (show (j.castSucc : Fin (M + 1)) = 0 from Fin.ext (Nat.eq_zero_of_not_pos positive))]
  · have late : (additiveOuterLeadNode hmodel A').val < j.val := by
      have bound := (additiveOuterLeadNode hmodel A').isLt
      omega
    have present := parentPresent ((Nat.zero_le _).trans_lt late)
    have childLast : (PacketLabel.child j α 0).1 = Fin.last M := Fin.ext final
    let leaf (ν : Space M) (w : ComplexSpace N) : ℂ :=
      additivePrefixValue hmodel X A' word sign M le_rfl ν (Fin.append w (fun _ : Fin L => (1 : ℂ)))
    have analytic (ν : Space M) : AnalyticOnNhd ℂ (leaf ν) (Metric.ball (complexify b') (additiveOrdRadius X A')) := by
      refine (analyticOnNhd_additivePrefixValue_last hmodel X A' word sign ν).comp (fun w _ => analyticAt_append_one w) ?_
      intro w hw
      change complexOrdinaryPart (Fin.append w (fun _ : Fin L => (1 : ℂ))) ∈ Metric.ball (complexify b') (additiveOrdRadius X A')
      rw [ordinary_append_one]
      exact hw
    obtain ⟨W,named⟩ := exists_request_of_label (n := N) (k := L) b' sign (PacketLabel.child j α 0)
    let window := (buildInitialPlan_local core W).working
    have requested : (sign,PacketLabel.child j α 0) ∈ window.labels := (buildInitialPlan_local core W).refines.1 named
    let U := flagCoefficient_local (((additiveTree X A' word pd).array sign).coeff
      (exponentOfCoordinates M (leafExponent_local (PacketLabel.child j α 0) childLast)))
    have agree : ∀ w ∈ additivePlanRoom hmodel X A' word (additiveChartData A') pd window,
        U.value w = leaf (leafExponent_local (PacketLabel.child j α 0) childLast) w := by
      intro w hw
      have read := additiveTerminal_raw_eq_prefixValue hmodel X A' word W sign (PacketLabel.child j α 0) childLast
        (Or.inl requested) childPresent (Fin.append w (fun _ : Fin L => (1 : ℂ)))
        (by rw [ordinary_append_one]; exact hw)
      refine Eq.trans ?_ read
      unfold additiveRawFun
      rw [ite_eq_right (childRoot α),ite_eq_right childPresent,dite_eq_left childLast]
      change U.value w = U.value (complexOrdinaryPart (Fin.append w (fun _ : Fin L => (1 : ℂ))))
      rw [ordinary_append_one]
    obtain ⟨Λ,domainΛ,valueΛ⟩ := ordinaryCoefficient_on_room U Metric.isOpen_ball
      (Metric.mem_ball_self (additiveOrdRadius_pos X A'))
      (isOpen_additivePlanRoom hmodel X A' word (additiveChartData A') pd window)
      (germ_mem_additivePlanRoom hmodel X A' word (additiveChartData A') pd window) (analytic _) agree
    rw [← terminalExponent_zero_child j α childLast]
    refine ⟨Λ,domainΛ.ge,fun r x _ _ => ?_⟩
    have last (d : ℕ) (bound : d ≤ M) (top : d = M) (γ : Space d) (y : ComplexSpace (N + L)) :
        additivePrefixValue hmodel X A' word sign M le_rfl (fun i => γ (Fin.cast top.symm i)) y =
          additivePrefixValue hmodel X A' word sign d bound γ y := by
      subst top
      rfl
    refine (value sign _ r x).trans ?_
    rw [late_parent sign α late present,valueΛ,← additivePrefixValue_snoc_zero rows X fresh word sign α x]
    refine (last (j.val + 1) j.isLt final (Fin.snoc α 0) x).symm.trans ?_
    exact additivePrefixValue_last_of_ordinary hmodel X A' word sign _ x _ (ordinary_append_one _).symm

#print axioms additive_unusedFamily

end Hilbert16.AdditiveA

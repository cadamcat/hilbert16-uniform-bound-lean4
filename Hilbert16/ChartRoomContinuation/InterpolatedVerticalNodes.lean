import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.DependentLogVertical
import Hilbert16.ChartRoomContinuation.FreeAdjacentVertical
import Hilbert16.ChartRoomContinuation.FreeBoundaryVertical
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.CxValues
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Vertical jets of all selected chart logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
  {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)

local notation "P" => t.path
local notation "D" => chartDetermination E t.path I.formula.test.value
  I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic

/-- All canonical logarithms have finite-order vertical jets on the angular
ranges of their own band and the earlier bands. The induction evaluates
the explicit formulas of the actual selected path.
Source: `02-flags.tex:288–336,389–407,510–547`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_verticalNodes {N : ℕ} (hN : 2 ≤ N) (rules : FollowsFreeRules t.path) :
    ∀ i, ChartVerticalNodeJets D N i := by
  apply node_induction
  intro i later
  by_cases free : i ∈ range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    by_cases last : (F.freeNode l).val + 1 = m
    · obtain ⟨A, q, B, tuning, rule⟩ := rules
      have formula := rule_last (globalFreeNodeRule_on_domain (rule l)) last
      refine ⟨1, 0, zero_le_one, ?_⟩
      filter_upwards [eventually_gt_atTop (P).start] with u hu
      intro j hj
      let U := chartVerticalSlice P j u
      have axial : (P).referenceLog (F.freeNode l) u = Real.exp u := by
        rw [(P).free_agreement l u hu, formula.1 _ (I.entire.symm ▸ mem_univ _)]
        rw [← Complex.ofReal_exp, Complex.ofReal_re]
      rw [axial]
      have hol : EqOn (chartVerticalLog D (F.freeNode l) u) (vexp 1 u) U := by
        intro w hw
        rw [interpolatedPath_vertical_free E I l, formula.1 _ (I.entire.symm ▸ mem_univ _)]
        simp only [vexp, Complex.ofReal_one, one_mul]
      have openU : IsOpen U := isOpen_Ioo
      simpa only [one_mul, abs_one, plog, pow_zero, mul_one] using
        (vexp_jets (S := N) 1 u U).congr openU hol
    · have hnext : (F.freeNode l).val + 1 < m := by have := (F.freeNode l).isLt; omega
      let next : Fin m := ⟨(F.freeNode l).val + 1, hnext⟩
      have laterNext : F.freeNode l < next := Fin.lt_def.mpr (by simp [next])
      by_cases nextFree : next ∈ range F.freeNode
      · obtain ⟨nxt, heq⟩ := nextFree
        have adjacent : (F.freeNode nxt).val = (F.freeNode l).val + 1 := congrArg Fin.val heq
        have hNxt : F.freeNode l < F.freeNode nxt := heq.symm ▸ laterNext
        obtain ⟨K, p, Knonneg, laterJets⟩ := later (F.freeNode nxt) hNxt
        obtain ⟨L, q, Lnonneg, gapJets⟩ :=
          interpolatedPath_free_free_gap_vertical E I hN rules adjacent later
        refine ⟨K + L, max p q, add_nonneg Knonneg Lnonneg, ?_⟩
        filter_upwards [laterJets, gapJets, interpolatedPath_slices_thin t.geometry,
          (t.geometry.reference_diverges (F.freeNode nxt)).eventually_ge_atTop 1,
          (t.geometry.gap_diverges (F.freeNode l) (F.freeNode nxt) hNxt).eventually_ge_atTop 1]
          with u hu hv thin f₁ gap₁
        intro j hj
        let U := chartVerticalSlice P j u
        let f := (P).referenceLog (F.freeNode l) u
        let f' := (P).referenceLog (F.freeNode nxt) u
        let gap := f - f'
        have openU : IsOpen U := isOpen_Ioo
        have smooth (i : Fin m) : VSm (chartVerticalLog D i u) U :=
          interpolatedPath_slice_smooth E I (fun v hv => (thin j v hv).trans (by norm_num)) i
        have hsum := (hu j (hj.trans hNxt.le)).add openU (hv j hj) (smooth _)
          ((smooth (F.freeNode l)).sub (smooth (F.freeNode nxt)))
        have identity : EqOn (chartVerticalLog D (F.freeNode l) u)
            (fun v => chartVerticalLog D (F.freeNode nxt) u v +
              (chartVerticalLog D (F.freeNode l) u v - chartVerticalLog D (F.freeNode nxt) u v)) U :=
          fun v _ => by ring
        have fnle : f' ≤ f := by change 1 ≤ gap at gap₁; linarith
        have gaple : gap ≤ f := by change 1 ≤ f' at f₁; linarith
        have lf : 1 ≤ f := f₁.trans fnle
        have mono (x A : ℝ) (r : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hxf : x ≤ f) (hr : r ≤ max p q) :
            A * x * plog r x ≤ A * f * plog (max p q) f :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxf hA)
            ((plog_mono_pow hx hr).trans (plog_mono hx hxf _)) (plog_nonneg hx _) (by positivity)
        apply (hsum.congr openU identity).mono
        change K * f' * plog p f' + L * gap * plog q gap ≤ (K + L) * f * plog (max p q) f
        calc
          _ ≤ K * f * plog (max p q) f + L * f * plog (max p q) f :=
            add_le_add (mono f' K p Knonneg f₁ fnle (le_max_left _ _))
              (mono gap L q Lnonneg gap₁ gaple (le_max_right _ _))
          _ = _ := by ring
      · exact interpolatedPath_free_boundary_vertical E I (by omega) rules rfl nextFree later
  · exact interpolatedPath_dependent_vertical E I hN free later

#print axioms interpolatedPath_verticalNodes

end Hilbert16.FramePolynomial.ChartRoomAssembly

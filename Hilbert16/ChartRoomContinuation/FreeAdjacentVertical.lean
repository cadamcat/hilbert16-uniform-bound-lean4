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
import Hilbert16.ChartRoomContinuation.ChartClock
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.FixedCapVertical
import Hilbert16.ChartRoomContinuation.FreeGapJets
import Hilbert16.FlagPaths.CapBound
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.EntireCapDefs
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-! # Vertical jets of a gap between consecutive free chart nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Eventual finite-order vertical jet control of the gap on its own and
the earlier angular slices. Source: `02-flags.tex:395–397,510–547`. -/
def ChartVerticalGapJets {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (N : ℕ) (i l : Fin m) : Prop :=
  ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, ∀ j ≤ i,
    VJ N (K * (P.referenceLog i u - P.referenceLog l u) *
        plog p (P.referenceLog i u - P.referenceLog l u))
      (fun v => chartVerticalLog D i u v - chartVerticalLog D l u v)
      (chartVerticalSlice P j u)


variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
  {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)

local notation "P" => t.path
local notation "D" => chartDetermination E t.path I.formula.test.value
  I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic

theorem interpolatedPath_vertical_free (l : Fin k) (u v : ℝ) :
    chartVerticalLog D (F.freeNode l) u v = (P).freeLog ((u : ℂ) + Complex.I * v) l :=
  flagLogVector_free F _ _ l

/-- Consecutive free logarithms have controlled vertical gap jets given
the later logarithms. The capped branch uses the actual entire cap at its
fixed positive tuning. Source: `02-flags.tex:426–447,510–547`. -/
theorem interpolatedPath_free_free_gap_vertical {N : ℕ} (hN : 2 ≤ N)
    (rules : FollowsFreeRules t.path) {l next : Fin k}
    (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    (later : ∀ c, F.freeNode l < c → ChartVerticalNodeJets D N c) :
    ChartVerticalGapJets D N (F.freeNode l) (F.freeNode next) := by
  let G := t.geometry
  obtain ⟨A, q, back, tuning, rule⟩ := rules
  by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
  · obtain ⟨owner, child, hOwner⟩ := capped
    have cap := rule_capped (globalFreeNodeRule_on_domain (rule l)) adjacent hOwner
    let x := capInput (gapAt A q (F.freeNode l) (F.freeNode next))
      (tuning l * A.scale q (F.freeNode child))
    let f := (P).referenceLog (F.freeNode child)
    have xpos : 0 < x := cap.input_pos
    have tpos := cap.tuning_pos
    have lateChild : F.freeNode l < F.freeNode child := hOwner.2.2.1
    obtain ⟨K, p, Knonneg, vertical⟩ := later (F.freeNode child) lateChild
    let bound := 4 * capCoreConst N * (1 + 2 * capConst N K p) ^ N
    have nonneg : 0 ≤ bound := by
      dsimp [bound]
      have := capCoreConst_nonneg N
      have := capConst_nonneg N Knonneg p
      positivity
    refine ⟨bound, ((p + 1) * N) * N, nonneg, ?_⟩
    filter_upwards [eventually_gt_atTop (P).start, vertical,
      interpolatedPath_slices_thin G,
      interpolatedPath_vertical_close E I hN (later (F.freeNode child) lateChild) (by norm_num : (0 : ℝ) < 1 / 2),
      fixedCap_eventual_separation (a := (P).anchor) xpos tpos
        (referenceLog_eventually_ge_clock G (F.freeNode child)) (G.reference_diverges _)]
      with u hu hjet thin close hCap
    intro j hj
    let U := chartVerticalSlice P j u
    let g := chartVerticalLog D (F.freeNode child) u
    let X := vexp x (u - (P).anchor)
    let Y := fun v => (tuning l : ℂ) * Complex.exp (g v)
    have openU : IsOpen U := isOpen_Ioo
    have gs : VSm g U :=
      interpolatedPath_slice_smooth E I (fun v hv => (thin j v hv).trans (by norm_num)) _
    have jet := fixedCap_vertical_jets openU xpos tpos Knonneg hCap.1 hCap.2.1
      hCap.2.2.1 hCap.2.2.2 g gs (hjet j (hj.trans lateChild.le)) (close j (hj.trans lateChild.le))
    have value := (globalFreeNodeRule_capped_reference_estimates A q P back tuning l next child
      adjacent owner hOwner (rule l) u hu).1
    change VJ N (bound * ((P).referenceLog (F.freeNode l) u - (P).referenceLog (F.freeNode next) u) *
      plog (((p + 1) * N) * N) ((P).referenceLog (F.freeNode l) u - (P).referenceLog (F.freeNode next) u))
      (fun v => chartVerticalLog D (F.freeNode l) u v - chartVerticalLog D (F.freeNode next) u v) U
    rw [value]
    apply jet.congr openU
    intro v hv
    let z := (u : ℂ) + Complex.I * v
    have idℂ := cap.formula z (I.entire.symm ▸ mem_univ z)
    change (P).freeLog z l = (P).freeLog z next +
      (tuning l : ℂ) * Complex.exp ((P).freeLog z child) *
        (1 - Complex.exp (-((x : ℂ) * Complex.exp (z - ((P).anchor : ℂ)) /
          ((tuning l : ℂ) * Complex.exp ((P).freeLog z child))))) at idℂ
    have xEq : (x : ℂ) * Complex.exp (z - ((P).anchor : ℂ)) = X v := by
      simp only [X, vexp, z, Complex.ofReal_sub]
      congr 2
      ring
    change chartVerticalLog D (F.freeNode l) u v - chartVerticalLog D (F.freeNode next) u v = _
    rw [interpolatedPath_vertical_free E I l, interpolatedPath_vertical_free E I next]
    change (P).freeLog z l - (P).freeLog z next = Y v * (1 - Complex.exp (-(X v / Y v)))
    rw [idℂ, xEq, add_sub_cancel_left]
    simp only [Y, g, interpolatedPath_vertical_free E I]
    rfl
  · have uncapped := rule_uncapped (globalFreeNodeRule_on_domain (rule l)) adjacent capped
    let x := gapAt A q (F.freeNode l) (F.freeNode next)
    have xpos : 0 < x := uncapped.1
    refine ⟨1, 0, zero_le_one, ?_⟩
    filter_upwards [eventually_gt_atTop (P).start] with u hu
    intro j hj
    let U := chartVerticalSlice P j u
    let X := vexp x (u - (P).anchor)
    have value := (globalFreeNodeRule_uncapped_reference_controls A q P back tuning l next
      adjacent capped (rule l) u hu).1
    have jets : VJ N (expGap x (P).anchor u) X U := by
      simpa only [X, expGap, abs_of_pos xpos] using (vexp_jets (S := N) x (u - (P).anchor) U)
    have formula : EqOn (fun v => chartVerticalLog D (F.freeNode l) u v -
        chartVerticalLog D (F.freeNode next) u v) X U := by
      intro v hv
      let z := (u : ℂ) + Complex.I * v
      have idℂ := uncapped.2.2 z (I.entire.symm ▸ mem_univ z)
      have xEq : (x : ℂ) * Complex.exp (z - ((P).anchor : ℂ)) = X v := by
        simp only [X, vexp, z, Complex.ofReal_sub]
        congr 2
        ring
      change chartVerticalLog D (F.freeNode l) u v - chartVerticalLog D (F.freeNode next) u v = _
      rw [interpolatedPath_vertical_free E I l, interpolatedPath_vertical_free E I next]
      change (P).freeLog z l - (P).freeLog z next = X v
      change (P).freeLog z l = (P).freeLog z next +
        (x : ℂ) * Complex.exp (z - ((P).anchor : ℂ)) at idℂ
      rw [idℂ, xEq, add_sub_cancel_left]
    change (P).referenceLog (F.freeNode l) u - (P).referenceLog (F.freeNode next) u =
      expGap x (P).anchor u at value
    rw [value]
    have openU : IsOpen U := isOpen_Ioo
    simpa only [one_mul, plog, pow_zero, mul_one] using jets.congr openU formula

#print axioms interpolatedPath_free_free_gap_vertical

end Hilbert16.FramePolynomial.ChartRoomAssembly

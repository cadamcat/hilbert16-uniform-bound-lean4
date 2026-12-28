import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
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
import Hilbert16.ChartRoomContinuation.ChartLogarithmAxis
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.FixedTowerVertical
import Hilbert16.ChartRoomContinuation.FreeAdjacentVertical
import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.CxTower
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.Separation.BlockBoundary
import Hilbert16.Separation.BoundaryFreeIdentity
import Hilbert16.Separation.FreeGapPaths
/-! # The vertical induction step at a free boundary logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The selected tower and its additive exponential have bounded vertical
jets on the angular slices of a free node followed by a dependent node.
Source: `02-flags.tex:323–336,449–468,517–523`. -/
theorem interpolatedPath_free_boundary_vertical
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) {N : ℕ} (hN : 1 ≤ N)
    (rules : FollowsFreeRules t.path) {l : Fin k} {next : Fin m}
    (adjacent : next.val = (F.freeNode l).val + 1) (dependent : next ∉ range F.freeNode) :
    let P := t.path
    let D := chartDetermination E P I.formula.test.value
      I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic
    (∀ c, F.freeNode l < c → ChartVerticalNodeJets D N c) →
      ChartVerticalNodeJets D N (F.freeNode l) := by
  intro P D later
  let G := t.geometry
  obtain ⟨A, q, back, tuning, rule⟩ := rules
  obtain ⟨length, chain, terminal, boundary⟩ :=
    rule_boundary (globalFreeNodeRule_on_domain (rule l)) adjacent dependent
  have lengthPos := boundary.length_pos
  have terminalLater : F.freeNode l < F.freeNode terminal := by
    have chainMono : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun j => (boundary.links j).2.1
    have start : F.freeNode l < chain 0 := Fin.lt_def.mpr (by rw [boundary.chain_zero]; omega)
    rw [← boundary.chain_last]
    exact start.trans_le (chainMono.monotone (Fin.zero_le _))
  obtain ⟨K, p, Knonneg, laterJets⟩ := later (F.freeNode terminal) terminalLater
  obtain ⟨_, _, axis⟩ := interpolatedPath_logarithm_axis E I
  let x := Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  have xPos : 0 < x := boundary.input_pos
  let f := P.referenceLog (F.freeNode terminal)
  let W := 4 * G.constant
  have Wnonneg : 0 ≤ W := by dsimp [W]; positivity [G.constant_positive]
  have threshold := fixedTower_eventual_threshold (N := N) (p := p) (length := length)
    K W Knonneg Wnonneg ((G.reference_diverges (F.freeNode terminal)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))
  let c := clevelConst N length (K, p)
  let B : ℝ := 2 ^ N * (c.1 + Real.exp 1) ^ 2
  let r := c.2 + c.2
  have Bnonneg : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, r, by positivity, ?_⟩
  filter_upwards [laterJets, threshold, interpolatedPath_slices_thin G,
    eventually_gt_atTop P.start, eventually_gt_atTop G.commonStart,
    (G.reference_diverges (F.freeNode terminal)).eventually_ge_atTop 1]
    with u hjets hthr thin hu hstart hf
  intro j hj
  let parent := F.freeNode l
  let T := levelFun length (fun v => 2 * f v) u
  let X := vexp x (u - P.anchor)
  let g (v : ℝ) := 2 * chartVerticalLog D (F.freeNode terminal) u v
  let tower (v : ℝ) := (Complex.exp^[length]) (g v)
  let U := chartVerticalSlice P j u
  have real : P.referenceLog parent u = T ^ 2 + expGap x P.anchor u := by
    have h : P.referenceLog parent u = towerFun length f u + expGap x P.anchor u :=
      (Hilbert16.Separation.boundary_free_reference_and_rate P l terminal (length - 1) x
        boundary.formula hu).1
    rwa [towerFun_eq lengthPos] at h
  have T₁ : 1 ≤ T := by
    have h := le_levelFun (fun v => 2 * f v) length u
    change 1 ≤ f u at hf
    linarith
  have positiveInput : 0 < expGap x P.anchor u := expGap_pos xPos _ _
  have parent1 : 1 ≤ P.referenceLog parent u := by nlinarith
  have parentStart : (G.room true parent).start < u := by rwa [G.common_start true parent]
  have hp := G.rates_positive true parent u parentStart
  have horder : P.rate parent u ≤ P.rate j u := by
    rcases hj.eq_or_lt with same | earlier
    · exact le_of_eq (congrArg (fun i => P.rate i u) same).symm
    · exact (G.real_rate_order true parent j parent u parentStart earlier).le
  have rate := (div_le_iff₀ G.constant_positive).mp
    (G.real_rate_bounds true parent parent u parentStart).1
  have hT : T ≤ P.rate parent u * G.constant := by nlinarith
  have hw (v : ℝ) (hv : v ∈ U) : |v| * T ≤ W := by
    have width := (abs_lt.mpr hv).le.trans (div_le_div_of_nonneg_left (by norm_num) hp horder)
    have hspan := (le_div_iff₀ hp).mp width
    calc
      _ ≤ |v| * (P.rate parent u * G.constant) :=
        mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ = (|v| * P.rate parent u) * G.constant := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hspan G.constant_positive.le
  have hjpos : 0 < P.rate j u := hp.trans_le horder
  have zeroIn : (0 : ℝ) ∈ U := abs_lt.mp (by simpa using div_pos (by norm_num : (0 : ℝ) < 4) hjpos)
  have gs := interpolatedPath_slice_smooth E I (fun v hv => (thin j v hv).trans (by norm_num))
    (F.freeNode terminal)
  have gzero : g 0 = ((2 * f u : ℝ) : ℂ) := by
    have value : D.logarithm (F.freeNode terminal) (u : ℂ) = (f u : ℂ) := axis _ u hu
    simp [g, chartVerticalLog, value]
  have poly := plog_mono hf (by change f u ≤ 2 * f u; linarith) p
  have gjet : VJ N (K * (2 * f u) * plog p (2 * f u)) g U := by
    apply ((hjets j (hj.trans terminalLater.le)).const_mul isOpen_Ioo gs (2 : ℂ)).mono
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    change 2 * (K * f u * plog p (f u)) ≤ _
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left poly (by positivity))
  have towerJets := fixedTower_square_vertical hN lengthPos (gs.const_mul (2 : ℂ)) Knonneg
    (by change 1 ≤ f u at hf; linarith) gzero zeroIn gjet hw hthr
  have towerSmooth : VSm tower U := (gs.const_mul (2 : ℂ)).cexp_iterate length
  have xjets : VJ N (expGap x P.anchor u) X U := by
    simpa only [X, expGap, abs_of_pos xPos] using (vexp_jets (S := N) x (u - P.anchor) U)
  have total := towerJets.add isOpen_Ioo xjets
    (fun s => (towerSmooth s).pow 2) (vexp_smooth _ _ _)
  have formula : EqOn (chartVerticalLog D parent u) (fun v => tower v ^ 2 + X v) U := by
    intro v hv
    let z := (u : ℂ) + Complex.I * v
    have eq := boundary.formula z (I.entire.symm ▸ mem_univ z)
    have xEq : (x : ℂ) * Complex.exp (z - (P.anchor : ℂ)) = X v := by
      simp only [X, vexp, z, Complex.ofReal_sub]
      congr 2
      ring
    rw [interpolatedPath_vertical_free E I l]
    change P.freeLog z l = _
    rw [eq, xEq, cexp_sq_iterate lengthPos]
    have h := interpolatedPath_vertical_free E I terminal u v
    change chartVerticalLog D (F.freeNode terminal) u v = P.freeLog z terminal at h
    simp only [tower, g, h]
    rfl
  apply (total.congr isOpen_Ioo formula).mono
  change B * T ^ 2 * plog r (T ^ 2) + expGap x P.anchor u ≤
    (B + 1) * P.referenceLog parent u * plog r (P.referenceLog parent u)
  have hT₂ : 1 ≤ T ^ 2 := by nlinarith
  have hpart : T ^ 2 ≤ P.referenceLog parent u := by linarith
  have inputPart : expGap x P.anchor u ≤ P.referenceLog parent u := by nlinarith
  have hp1 := one_le_plog parent1 r
  calc
    _ ≤ B * P.referenceLog parent u * plog r (P.referenceLog parent u) +
        P.referenceLog parent u * plog r (P.referenceLog parent u) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hpart Bnonneg) (plog_mono hT₂ hpart r)
        (plog_nonneg hT₂ r) (by positivity))
        (inputPart.trans (le_mul_of_one_le_right (zero_le_one.trans parent1) hp1))
    _ = _ := by ring

#print axioms interpolatedPath_free_boundary_vertical

end Hilbert16.FramePolynomial.ChartRoomAssembly

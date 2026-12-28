import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMixedClockRate
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.AtPoint
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.ChartInputs
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.EnteringBudget
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteRequests
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LossAbsorption
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.NeighbourJets
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.PathBudget
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.PoleInputs
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightBudget
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RetainedScales
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.Separation.JoinEnvelope
/-! # The prescribed rate of a mixed cutoff label

The finite jet order and the fixed clock comparison select a
neighbouring-bin decay rate. The family controls only the losses
paid by the ratio of the current scale to the cutoff cost.
Source: 08-mixed.tex:707–768,1041–1071,1185–1222; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PrefixLeadModulus Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

set_option maxHeartbeats 1000000 in
/-- Each sourced label pays its cutoff rate before the controls of the test family. -/
theorem source_label_fixed (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hp : X.LabelWeighted array sign j α) (hν : 0 ≤ X.charge α)
    (node : Fin m) (cos : Option (Fin m)) (hsrc : X.sourceMechanism j.val = some (node, cos)) (J : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      (X.plan array R').working.derivatives.sup List.length + 1 ≤ J →
      (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ {ι : Type} (T : ControlledPacketTests F b (X.plan array R').working ι)
      (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)),
      (∀ i, ChartTestRooms X.extension (T.test i)) →
      (∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) →
      EventuallyInThreshold T fun Kbound H =>
      ∀ i w, w ∈ (X.plan array R').working.derivatives → ∀ direction z,
        z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            Kbound * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))) := by
  classical
  have hlead : X.lead < j := Fin.lt_def.mpr hp.2.2.1
  have hbin : j.val < X.binLimit := hp.2.2.2
  obtain ⟨hnode, hdep, hbefore, hlater⟩ := X.sourceMechanism_spec j node cos hsrc
  obtain ⟨Kr, hKr, clock⟩ := source_clock_inputs_fixed X j
  obtain ⟨p₀, Kc, ac, N, hKc, hac, hneighbour⟩ :=
    neighbour_jets X (X.charge α) hν j α J Kr hKr hlead hbin
  refine ⟨ac / 2, half_pos hac, ?_⟩
  intro R' hJmax hmem ι T seed E' hrooms hE
  let Rw := (X.plan array R').working
  obtain ⟨hW, M, pw, εm, hcontrol⟩ := X.plan_chartControlled array R' T E'
  obtain ⟨Hc, hHc, hclock⟩ := clock Rw hW M pw εm
  obtain ⟨B, hB, hCorr⟩ := request_product_constant Rw.derivatives
  obtain ⟨Cpt, εw, Cw, hCpt, hεw, hεw1, hCw, hweight⟩ := weight_budget X j hbin J
  obtain ⟨Cb, hCb, hbudget⟩ := exponential_budget X (X.charge α) hν
  obtain ⟨Ka, hKa, Hp, hHp, hpole⟩ := pole_inputs X (X.charge α) hν j hlead Rw hW M pw εm
  obtain ⟨Ce, hCe, Hent, hHent, henter⟩ := owning_entering_budget X.extension T hrooms
  obtain ⟨Nd, Pd, hPd, hderivative⟩ := input_derivative_budget T Ce hCe
  obtain ⟨Hr, hHr, hret⟩ := SourceFactory.retained_scale_bounds X.extension T hrooms
  obtain ⟨He, hHe, herror⟩ := SourceFactory.error_threshold T X.nodes_pos (1 / 10) (by norm_num)
  obtain ⟨Hf, hHf, hfar⟩ := X.far_bins Rw M pw εm ((2 : ℝ) ^ (p₀ + 2))
  let Hl := raiseComparisonThreshold (⟨[]⟩ : RateThreshold m) T.threshold 1
  have hHl := raised_expressions T (⟨[]⟩ : RateThreshold m) (by simp) 1
  let Dn := (m + 1) * J
  let Q := Dn + N + Nd
  let Pind : ℝ := 6 * B * Cw * Kc * Cpt ^ Dn / εw ^ J
  let P : ℝ := (1 + ((n + k : ℕ) : ℝ) * Pd) * Pind
  have hP : 0 ≤ P := by dsimp [P, Pind]; positivity
  let Ds : ℝ := Ka * (Ce + 1)
  have hDs : 0 ≤ Ds := by dsimp [Ds]; positivity
  let Aloss : ℝ := (N : ℝ) * Ds + (Q : ℝ) * Cb
  have hAloss : 0 ≤ Aloss := by dsimp [Aloss]; positivity
  let η : ℝ := ac / (2 * (Aloss + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hidentity : η * (Aloss + 1) = ac / 2 := by
    dsimp [η]
    field_simp [ne_of_gt (by linarith : 0 < Aloss + 1)]
  have hpay : (N : ℝ) * (Ds * η) + (Q : ℝ) * (Cb * η) ≤ ac / 2 := by
    have h := hidentity
    dsimp [Aloss] at h
    nlinarith
  obtain ⟨Ks, Hs, hHs, hsmall⟩ := SourceFactory.current_cost_small X.extension T hrooms node hdep η hη
  let Fpref : ℝ := P * Real.exp ((N : ℝ) * (Ka * Ce) + (Q : ℝ) * Cb)
  let K₀ : ℝ := max 1 (max Ks Fpref)
  let H₀ : RateThreshold m := ⟨Hc.comparisons ++ Hp.comparisons ++ Hent.comparisons ++
    Hr.comparisons ++ He.comparisons ++ Hf.comparisons ++ Hl.comparisons ++
      T.threshold.comparisons ++ Hs.comparisons⟩
  refine ⟨K₀, H₀, ?_, ?_⟩
  · intro e he
    simp only [H₀, List.mem_append, or_assoc] at he
    rcases he with he | he | he | he | he | he | he | he | he
    · exact chartComparison_mem T (hHc e he)
    · exact chartComparison_mem T (hHp e he)
    · exact hHent e he
    · exact hHr e he
    · exact hHe e he
    · exact chartComparison_mem T (hHf e he)
    · exact hHl e he
    · exact ⟨e, he, rfl⟩
    · exact hHs e he
  intro Kbound H hK hKeep i w hw direction z hz admitted hready
  let Ti := T.test i
  have hJ : w.length + 1 ≤ J := (Nat.add_le_add_right (Finset.le_sup hw) 1).trans hJmax
  have hKmax : max Ks Fpref ≤ Kbound := (le_max_right 1 _).trans hK
  have hKs : Ks ≤ Kbound := (le_max_left _ _).trans hKmax
  have hPref : Fpref ≤ Kbound := (le_max_right _ _).trans hKmax
  have hKeepR : ∀ e ∈ Hr.comparisons, e ∈ H.comparisons := fun e he => hKeep e (by simp [H₀, he])
  have hKeepEnt : ∀ e ∈ Hent.comparisons, e ∈ H.comparisons := fun e he => hKeep e (by simp [H₀, he])
  have hreadyC : Hc.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyP : Hp.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyE : He.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyF : Hf.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyL : Hl.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  have hreadyT : T.threshold.Ready Ti.path z.re := fun e he => hready e (hKeep e (by simp [H₀, he]))
  rcases hcontrol i with ⟨hbox, hbg, him, hjets, hderiv, hdrift, hfree,
    hM, hbuffer, hpoly, herr, href, hord⟩
  have hOrdEq : complexOrdinaryPart (Ti.input z) = Ti.ordinary.value z := by
    funext t
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hboxInput : complexOrdinaryPart (Ti.input z) ∈ X.boxRoom := by
    rw [hOrdEq]; exact hbox sign j z hz
  have hOrdBall : Ti.ordinary.value z ∈ Metric.ball (complexify b) X.radius :=
    (X.boxRoom_sub (hbox sign j z hz)).2
  have hOrdInput : complexOrdinaryPart (Ti.input z) ∈ Metric.ball (complexify b) X.radius := by
    rw [hOrdEq]; exact hOrdBall
  have hscaleEq (l : Fin m) : flagScales X.baseExtension (Ti.input z) l =
      (Ti.geometry.determination sign j).scale l z :=
    flagScales_input_eq_scale X.extension Ti hz ((hrooms i).1 sign j z hz) l
  let s : ℝ := ((Ti.geometry.determination sign j).scale j z).re
  have hs : 1 ≤ s := (hret H hKeepR i sign j j le_rfl z hz hready).1
  have hretBase (l : Fin m) (hl : j ≤ l) : |(flagScales X.baseExtension (Ti.input z) l).re| +
      logPlusNorm (flagScales X.baseExtension (Ti.input z) l) ≤ 2 * s + 1 := by
    simpa only [hscaleEq l, s] using (hret H hKeepR i sign j l hl z hz hready).2
  let W : ℝ := Real.exp (Cb * (s + 1))
  have hb := hbudget j (Ti.input z) s (zero_le_one.trans hs) hOrdInput hretBase
  have hW₁ : 1 ≤ W := hb.1
  have hscales : ∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension (Ti.input z) l‖ ≤ W := hb.2.1
  have hshift : ∀ t, ‖(X.basePres (X.charge α) hν).shifted j.val t (Ti.input z)‖ ≤ W := hb.2.2
  have herrPoint := herror i sign j z hz hreadyE
  have hlarge := hfar Ti (hrooms i) hM hbuffer hpoly herr sign j z hbin hz hOrdBall herrPoint hreadyF
  have henterPoint : Ti.path.enteringExceptional j ≤ Ce + Ce * s :=
    henter H hKeepEnt i sign j node z hnode hdep hbefore hz hready
  have hgap (l : Fin m) (hl : j ≤ l) : Ti.path.referenceLog l z.re ≤ Ti.path.referenceLog j z.re := by
    rcases eq_or_lt_of_le hl with heq | hlt
    · exact le_of_eq (congrArg (fun q : Fin m => Ti.path.referenceLog q z.re) heq.symm)
    · have h := raised_ready_gap T (⟨[]⟩ : RateThreshold m) hreadyL j l hlt
      change (1 : ℝ) ≤ Ti.path.referenceLog j z.re - Ti.path.referenceLog l z.re at h
      linarith
  let Z := (Ti.geometry.determination sign j).scale j z
  have hlogUpper : logPlusNorm Z ≤ 2 * s + 1 := by
    have hh : |s| + logPlusNorm Z ≤ 2 * s + 1 := (hret H hKeepR i sign j j le_rfl z hz hready).2
    linarith [abs_nonneg s]
  have hZpos : 0 < ‖Z‖ := by dsimp [Z, BandDetermination.scale]; rw [Complex.norm_exp]; exact Real.exp_pos _
  have hlogZ : Real.log ‖Z‖ = ((Ti.geometry.determination sign j).logarithm j z).re := by
    dsimp [Z, BandDetermination.scale]; rw [Complex.norm_exp, Real.log_exp]
  have hlogPlus : Real.log ‖Z‖ ≤ logPlusNorm Z := Real.log_le_log hZpos (le_max_right 1 _)
  have hangular := (abs_le.mp (Ti.geometry.angular_real sign j j z le_rfl hz)).1
  have hLj : Ti.path.referenceLog j z.re ≤ 2 * (s + 1) := by linarith
  have hpath := hderivative i sign j z s Cb hz hreadyT hs hCb rfl henterPoint
    (by linarith) hLj hgap
  obtain ⟨δ, hδ, hδ1, hPole, hlogδ⟩ := hpole Ti (hcontrol i) (hrooms i) sign z hz hreadyP
  let U : ℝ := mechanismCost X.extension node cos (Ti.input z)
  have hU : 0 ≤ U := (SourceFactory.mechanismCost_positive X.extension Ti (hrooms i) hz node cos hlater).le
  have hsmallPoint : s ≤ η * U := hsmall Kbound H hKs
    (fun e he => hKeep e (by simp [H₀, he])) i sign j z hnode hbefore hz hready cos hlater
  have hlogδ' : Real.log δ⁻¹ ≤ Ka * Ce + (Ds * η) * U := by
    change Real.log δ⁻¹ ≤ Ka * (s + Ti.path.enteringExceptional j) at hlogδ
    have h₁ := mul_le_mul_of_nonneg_left henterPoint hKa
    have h₂ := mul_le_mul_of_nonneg_left hsmallPoint hDs
    dsimp [Ds] at h₂
    nlinarith
  have hlogW : Real.log W ≤ Cb + (Cb * η) * U := by
    dsimp [W]; rw [Real.log_exp]
    nlinarith [mul_le_mul_of_nonneg_left hsmallPoint (zero_le_one.trans hCb)]
  have hinput (q : ℤ)
      (hd₀ : Ti.input z ∈ (X.pres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val)
      (hd₁ : Ti.input z ∈ (X.pres (X.charge α) hν (bandStage X.binNode j.val) (q + 1)).extractDomain j.val)
      (hbq : binModulus X.baseExtension X.binNode (Ti.input z) ∈ binRange q) :
      NeighbourInput X (X.charge α) hν j Kr q W δ (Ti.input z) := by
    refine ⟨hW₁, hδ, hδ1, hPole, hboxInput, hd₀, hd₁, hbq, hshift, ?_, ?_⟩
    · intro l hl; exact hscales l (Fin.le_def.mpr hl)
    · exact hclock Ti (hcontrol i) (hrooms i) sign z hz hreadyC
  have hcost : ∀ r c, X.sourceMechanism j.val = some (r, c) →
      0 ≤ mechanismCost X.baseExtension r c (Ti.input z) := by
    intro r c hc
    exact (SourceFactory.mechanismCost_positive X.extension Ti (hrooms i) hz r c
      (X.sourceMechanism_spec j r c hc).2.2.2).le
  let Mw : ℝ := Cw * (Cpt * W) ^ Dn / εw ^ J
  let Md : ℝ := Kc * δ⁻¹ ^ N * W ^ N * Real.exp (-(ac * U))
  have hMw : 0 ≤ Mw := by dsimp [Mw]; positivity
  have hMd : 0 ≤ Md := by dsimp [Md]; positivity
  have hclose (q : ℤ) (hq : p₀ ≤ q) (hI : NeighbourInput X (X.charge α) hν j Kr q W δ (Ti.input z))
      (v : List (ComplexDerivativeSlot (n + k))) (hv : v.length ≤ J) :
      ‖complexIndependentJet v (neighbourDifference X (X.charge α) hν j α q) (Ti.input z)‖ ≤ Md := by
    have h := hneighbour q hq W δ (Ti.input z) hI hcost v hv
    rw [hsrc] at h
    exact h
  have hweights (q : ℤ) (v : List (ComplexDerivativeSlot (n + k))) (hv : v.length ≤ J) :
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) (Ti.input z)‖ ≤ Mw :=
    hweight (Ti.input z) W hW₁ hOrdInput hscales q v hv
  have hat := weighted_at_point X array Ti (seed i) (E' i) (hE i) sign j α hmem hp hν
    J w hJ direction z hz admitted Kr p₀ W δ B Mw Md Pd Nd hW₁ (zero_le_one.trans hB) hMw hMd
    (zero_le_one.trans hPd) (hCorr w hw) hlarge hinput hclose hweights hpath
  have hpoly : ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
      P * δ⁻¹ ^ N * W ^ Q * Real.exp (-(ac * U)) := by
    convert hat using 1
    dsimp [P, Pind, Mw, Md, Q]
    simp only [mul_pow, pow_add]
    ring
  have habsorb := polynomial_absorb (a := ac) (Bδ := Ka * Ce) (BW := Cb)
    (εδ := Ds * η) (εW := Cb * η) (N := N) (M := Q)
    hP (lt_of_lt_of_le zero_lt_one hW₁) hδ hU hlogδ' hlogW hpay
  exact hpoly.trans (habsorb.trans (mul_le_mul_of_nonneg_right hPref (Real.exp_pos _).le))

#print axioms source_label_fixed

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

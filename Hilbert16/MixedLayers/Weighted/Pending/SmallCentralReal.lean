import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralReal.RealHelpers
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.SmallTreeReal
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem analyticOnNhd_mixedSmallOutputJet (G : MixedTreeCoefficients S)
    (word : List (Fin a)) (P : MixedSmallPassage G) :
    AnalyticOnNhd ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word)
      (mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedSmallOuterBox G) := by
  induction word with
  | nil => simpa [mixedOutputJet] using P.analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ
          (fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest))
          (mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedSmallOuterBox G) :=
        ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest))
          (mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedSmallOuterBox G) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest)) =
          (fun p => fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest) p
            (mixedDirection (C.layout (Pi.single j 1)))) := rfl
      rw [heq] at happly
      exact happly

private theorem analyticOnNhd_independentJet_real (word : List (Fin a)) :
    AnalyticOnNhd ℝ (independentJet word K.transfer) K.domain := by
  induction word with
  | nil => exact K.transfer_analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℝ (fderiv ℝ (independentJet rest K.transfer)) K.domain :=
        ih.fderiv
      have happly : AnalyticOnNhd ℝ
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
            fderiv ℝ (independentJet rest K.transfer)) K.domain :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
          fderiv ℝ (independentJet rest K.transfer)) =
          (fun y => fderiv ℝ (independentJet rest K.transfer) y (Pi.single j 1)) := rfl
      rw [heq] at happly
      exact happly

private theorem mixedSmallOutputJet_real_identity {G : MixedTreeCoefficients S}
    (P : MixedSmallPassage G) (hC : (mixedTreeSize G).Compatible C) {y : Space a}
    (hy : y ∈ K.domain)
    (hclock : (mixedDirection (C.layout y)).1 ∈
      mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17)
    (hbox : (mixedDirection (C.layout y)).2 ∈ mixedSmallOuterBox G) :
    ∀ word : List (Fin a),
      mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word
        (mixedDirection (C.layout y)) =
        (independentJet word K.transfer y : ℂ) := by
  intro word
  let M : Space a →L[ℝ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hM (z : Space a) : M z = mixedDirection (C.layout z) := by
    have hdecomp : z = ∑ j : Fin a, z j • (Pi.single j (1 : ℝ) : Space a) := by
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
        (Finset.univ_sum_single z).symm
    have hlayout : C.layout z = ∑ j : Fin a, z j • C.layout (Pi.single j 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    simp only [M, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [hlayout]
    ext <;>
      simp only [mixedDirection, complexify, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
  have hdir (j : Fin a) : M (Pi.single j (1 : ℝ)) =
      mixedDirection (C.layout (Pi.single j 1)) := by rw [hM]
  have hT : 0 ≤ P.threshold / 2 := by linarith [P.offset_large, P.threshold_large]
  have hclocksOpen : IsOpen (mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17) :=
    smallCentralReal_isOpen_clocks S hT (P.offset / 2) 17
  have hboxOpen : IsOpen (mixedSmallOuterBox G) := smallCentralReal_isOpen_outerBox G
  let Q := mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedSmallOuterBox G
  let U : Set (Space a) := K.domain ∩ M ⁻¹' Q
  have hQopen : IsOpen Q := hclocksOpen.prod hboxOpen
  have hU : IsOpen U := K.domain_open.inter (hQopen.preimage M.continuous)
  have hyU : y ∈ U := by
    refine ⟨hy, ?_⟩
    change M y ∈ Q
    change (M y).1 ∈ mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ∧
      (M y).2 ∈ mixedSmallOuterBox G
    rw [hM y]
    exact ⟨hclock, hbox⟩
  have h₁ : C.amplitude ≤ G.amplitude := by
    linarith [hC.1, (mixedTreeSize G).amplitude_positive, (mixedTreeSize G).tree_amplitude]
  have h₂ : C.inputRadius ≤ G.inputRadius := by
    linarith [hC.2.1, (mixedTreeSize G).input_positive, (mixedTreeSize G).tree_input]
  have h₃ : C.parameterSlack ≤ G.parameterRadius := by
    linarith [hC.2.2, (mixedTreeSize G).parameter_positive, (mixedTreeSize G).tree_parameter]
  have hrealIdentity {z : Space a} (hz : z ∈ U) :
      (K.transfer z : ℂ) = Function.uncurry (mixedSmallTreeOutput G) (M z) := by
    have hid := mixedSmall_tree_real G C h₁ h₂ h₃ z hz.1
    simpa [mixedDirection, mixedKernelPoint, hM z] using hid
  have hjets : ∀ word : List (Fin a), ∀ z ∈ U,
      mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word (M z) =
        (independentJet word K.transfer z : ℂ) := by
    intro word
    induction word with
    | nil =>
        intro z hz
        simpa [mixedOutputJet, independentJet] using (hrealIdentity hz).symm
    | cons j rest ih =>
        intro z hz
        change z ∈ K.domain ∧ M z ∈ Q at hz
        have hzparts : z ∈ K.domain ∧ M z ∈ Q := hz
        have hanalytic := analyticOnNhd_mixedSmallOutputJet (C := C) (K := K) G rest P
        have hdiff : DifferentiableAt ℂ
            (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest) (M z) :=
          (hanalytic (M z) hzparts.2).differentiableAt
        have hF : HasFDerivAt (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest)
            (fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest) (M z)) (M z) :=
          hdiff.hasFDerivAt
        have hFr : HasFDerivAt (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest)
            ((fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest) (M z)).restrictScalars ℝ)
            (M z) := hF.restrictScalars (𝕜 := ℝ)
        have hcomp := hFr.comp z M.hasFDerivAt
        have hchain : fderiv ℝ (fun z' : Space a =>
            mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest (M z')) z =
            ((fderiv ℂ (mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest) (M z)).restrictScalars ℝ).comp M :=
          hcomp.fderiv
        have hrealJetDiff : DifferentiableAt ℝ (independentJet rest K.transfer) z :=
          (analyticOnNhd_independentJet_real rest z hzparts.1).differentiableAt
        have hcastComp := (Complex.ofRealCLM.hasFDerivAt).comp z hrealJetDiff.hasFDerivAt
        have hcast : fderiv ℝ (fun z' : Space a =>
            ((independentJet rest K.transfer z' : ℝ) : ℂ)) z =
            (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
              (fderiv ℝ (independentJet rest K.transfer) z) := by
          have hcastfun : (fun z' : Space a =>
              ((independentJet rest K.transfer z' : ℝ) : ℂ)) =
              (Complex.ofRealCLM ∘ independentJet rest K.transfer) := rfl
          rw [hcastfun, hcastComp.fderiv]
        have hUnhd : U ∈ nhds z := hU.mem_nhds hz
        have heq : (fun z' : Space a =>
            mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) rest (M z')) =ᶠ[nhds z]
            (fun z' => ((independentJet rest K.transfer z' : ℝ) : ℂ)) := by
          filter_upwards [hUnhd] with z' hz'
          exact ih z' hz'
        have hfdEq := heq.fderiv_eq (𝕜 := ℝ)
        have hderivValue := congrArg
          (fun T : Space a →L[ℝ] ℂ => T (Pi.single j (1 : ℝ))) hfdEq
        rw [hchain, hcast] at hderivValue
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          hdir, Complex.ofRealCLM_apply] at hderivValue
        simpa only [mixedOutputJet, independentJet] using hderivValue
  simpa [hM y] using hjets word y hyU

/- Proof sketch. As `fastCentral_real` (`FastCentralReal.lean`), with the real identity `mixedSmall_tree_real` in place of
`P.real_identity`: the compatibility `hC` gives `C.amplitude ≤ (mixedTreeSize G).amplitude ≤ G.amplitude` (and the
input and parameter radii; `mixedRoomFraction_le`), so at every admitted `v` the transfer is the tree output at the real
clocks. Near `A.arguments x` (open: `K.domain` open, `smallCentral_real_mem` and the clock margin) the real function
`K.transfer` and the tree output at real layout points agree, so their word jets agree (`independentJet` vs
`mixedOutputJet` at `mixedDirection (C.layout v)`, as in the fast proof); the chart point of a real point is the real
layout (`A.clock_identity`, `A.bounded_identity`). -/
/-- At real points over the free domain the central value is the actual jet.
Source: `08-mixed.tex:209–325,1140–1151,1222–1224`. -/
theorem smallCentral_real {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (hC : (mixedTreeSize G).Compatible C)
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedSmallInnerBox G) :
    ∀ x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos) (smallFreeDomain P κ),
      smallCentralValue G A word (complexify x) = Complex.ofReal (independentJet word K.transfer (A.arguments x)) := by
  intro x hx
  let E := fastExtension D
  let E' := E.restrict κ.radius κ.radius_pos
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E'.radius := hx.1
  have hs : (fun j => x (Fin.natAdd n j)) ∈ smallFreeDomain P κ := hx.2
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain
    exact ⟨E'.ball_inside (Metric.ball_subset_closedBall htball),
      (interior_subset hs).1⟩
  have hy : A.arguments x ∈ K.domain := A.admitted x hxD
  have hpoint : (fastChartData A).point (complexify x) =
      mixedDirection (C.layout (A.arguments x)) :=
    smallCentralReal_chartPoint_real P (fastChartData A) κ hx
  have hcentral := smallCentral_real_mem P κ x hx
  have hclockInner : (mixedDirection (C.layout (A.arguments x))).1 ∈
      mixedSmallClocks S P.threshold P.offset 1 := by
    change complexOrdinaryPart (complexify x) ∈
        Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
      ((fastChartData A).point (complexify x)).1 ∈ mixedSmallClocks S P.threshold P.offset 1 at hcentral
    simpa [hpoint] using hcentral.2
  have hclockOuter : (mixedDirection (C.layout (A.arguments x))).1 ∈
      mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 :=
    smallCentralReal_clocks_mono S P.offset_large P.threshold_large hclockInner
  have htcomplex : complexify t ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) := by
    apply complexify_mem_ball.mpr
    rw [Metric.mem_ball] at htball ⊢
    calc
      dist t b < E'.radius := htball
      _ ≤ κ.radius / 2 := min_le_right _ _
      _ < 2 * κ.radius := by linarith [κ.radius_pos]
  have hboxInner : (mixedDirection (C.layout (A.arguments x))).2 ∈ mixedSmallInnerBox G := by
    have hb := hbox (complexify t) htcomplex
    have hpbox : ((fastChartData A).point (complexify x)).2 =
        fastCoefficientPoint (fastChartData A) (complexOrdinaryPart (complexify x)) := rfl
    have hb' : ((fastChartData A).point (complexify x)).2 ∈ mixedSmallInnerBox G := by
      rw [hpbox, show complexOrdinaryPart (complexify x) = complexify t by ext j; rfl]
      exact hb
    simpa [hpoint] using hb'
  have hboxOuter : (mixedDirection (C.layout (A.arguments x))).2 ∈ mixedSmallOuterBox G := by
    have hAmp : 0 < G.amplitude := G.amplitude_positive
    have hInput : 0 < G.inputRadius := G.input_positive
    have hParam : 0 < G.parameterRadius := G.parameter_positive
    change _ ∧ _ ∧ _ ∧ _ at hboxInner
    change _ ∧ _ ∧ _ ∧ _
    rcases hboxInner with ⟨he, hd, hz, hη⟩
    exact ⟨lt_trans he (by linarith [hAmp]),
      lt_trans hd (by linarith [hAmp]),
      lt_trans hz (by linarith [hInput]),
      lt_trans hη (by linarith [hParam])⟩
  have hjet := mixedSmallOutputJet_real_identity P hC hy hclockOuter hboxOuter word
  simpa [smallCentralValue, hpoint] using hjet

end Hilbert16.MixedLayers

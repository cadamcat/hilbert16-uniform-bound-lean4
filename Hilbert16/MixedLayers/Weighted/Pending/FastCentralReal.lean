import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksOpen
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
variable {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
  {Φ : MixedFastChartLibrary S} {P : MixedFastPassage S}

private theorem flagScaleVector_eq_of_equations {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let T := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (T^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_pos hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_neg hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (T^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                have hji : j ≤ i := le_of_not_gt hnot
                have htri := F.triangular i j hji
                exact hzero htri
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

private theorem flagScales_complexify_real (E : FlagChartExtension D)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have htdom : t ∈ D.ordinaryDomain := E.ball_inside (Metric.ball_subset_closedBall htball)
  have hsdom : s ∈ D.freeDomain := hx.2
  have happend : Fin.append t s = x := Fin.append_castAdd_natAdd
  have hbackground : E.background (complexify t) = complexify (D.background t) := by
    ext i
    exact E.real_agreement t htball i
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    simp [complexOrdinaryPart, complexify, t]
  have hfree : complexFreePart (complexify x) = complexify s := by
    ext l
    simp [complexFreePart, complexify, s]
  have hequations : flagScaleVector F (E.background (complexify t)) (complexify s) =
      complexify (D.scale (Fin.append t s)) := by
    apply flagScaleVector_eq_of_equations F (E.background (complexify t)) (complexify s)
      (complexify (D.scale (Fin.append t s)))
    · intro l
      simp only [complexify]
      rw [D.free_identity t htdom s hsdom l]
    · intro i hi
      have hpos : 0 < D.scale (Fin.append t s) i := D.positive t htdom s hsdom i
      have hdep := D.dependency t htdom s hsdom i hi
      have hreal : D.scale (Fin.append t s) i = Real.exp
          (∑ j, F.coefficient i j * D.scale (Fin.append t s) j + D.background t i) := by
        rw [← Real.exp_log hpos, hdep]
      have hcast : ((∑ j, F.coefficient i j * D.scale (Fin.append t s) j +
          D.background t i : ℝ) : ℂ) =
          (∑ j, (F.coefficient i j : ℂ) * (D.scale (Fin.append t s) j : ℂ)) +
            E.background (complexify t) i := by
        rw [hbackground]
        simp only [complexify, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul]
      change (D.scale (Fin.append t s) i : ℂ) =
        Complex.exp (∑ j, (F.coefficient i j : ℂ) *
          (D.scale (Fin.append t s) j : ℂ) + E.background (complexify t) i)
      rw [hreal, Complex.ofReal_exp, hcast]
  change flagScaleVector F (E.background (complexOrdinaryPart (complexify x)))
    (complexFreePart (complexify x)) = complexify (D.scale x)
  rw [hordinary, hfree, ← happend]
  exact hequations

private theorem flagComplexClock_real (E : FlagChartExtension D) {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c)) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagComplexClock E c o (complexify x) = (c.eval x : ℂ) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    rfl
  have hscales := flagScales_complexify_real E hx
  cases c with
  | primary i =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart, ClockExpression.eval,
        PrimaryCombination.eval, hordpart, hscales, o.real_agreement t htball,
        Complex.ofReal_sum, Complex.ofReal_mul, t, complexify]
  | ordinary v =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart, ClockExpression.eval,
        hordpart, o.real_agreement t htball, t]

private theorem mixedComplexLayout_complexify (y : Space a) :
    mixedComplexLayout C (complexify y) = mixedDirection (C.layout y) := by
  classical
  have hdecomp : y = ∑ j : Fin a, y j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single y).symm
  have hlayout : C.layout y = ∑ j : Fin a, y j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  ext <;>
    simp only [mixedComplexLayout, mixedDirection, complexify, hlayout, Finset.sum_apply,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
      Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul]

private theorem mixedFastOuterBox_open (S : MixedSpec) : IsOpen (mixedFastOuterBox S) := by
  let U₁ : Set (MixedCoefficientPoint S) :=
    {x | ‖x.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S)}
  let U₂ : Set (MixedCoefficientPoint S) :=
    {x | ‖x.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S)}
  let U₃ : Set (MixedCoefficientPoint S) :=
    {x | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4}
  let U₄ : Set (MixedCoefficientPoint S) :=
    {x | ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2}
  have h₁ : IsOpen U₁ := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  have h₂ : IsOpen U₂ := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  have h₃ : IsOpen U₃ := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  have h₄ : IsOpen U₄ := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  have hEq : mixedFastOuterBox S = (((U₁ ∩ U₂) ∩ U₃) ∩ U₄) := by
    ext x
    simp only [mixedFastOuterBox, mixedCoefficientBox, U₁, U₂, U₃, U₄,
      Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [hEq]
  exact ((h₁.inter h₂).inter h₃).inter h₄

private theorem fastChartPoint_real (Y : MixedChartData A (fastExtension D))
    (κ : MixedFastConstants g Φ) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos)
      (fastFreeDomain P κ)) :
    Y.point (complexify x) = mixedDirection (C.layout (A.arguments x)) := by
  classical
  let E := fastExtension D
  let E' := E.restrict κ.radius κ.radius_pos
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have htball : t ∈ Metric.ball b E'.radius := hx.1
  have hs : s ∈ fastFreeDomain P κ := hx.2
  have hsD : s ∈ D.freeDomain := (interior_subset hs).1
  have hxE : x ∈ flagRealDomain E D.freeDomain := by
    exact ⟨Metric.ball_subset_ball (min_le_left _ _) htball, hsD⟩
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ s ∈ D.freeDomain
    exact ⟨E'.ball_inside (Metric.ball_subset_closedBall htball), hsD⟩
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    rfl
  have hscales : flagScales E (complexify x) = complexify (D.scale x) :=
    flagScales_complexify_real E hxE
  have hclock (i : Fin 2) : flagComplexClock E (A.clockExpression i) (Y.clock i)
      (complexify x) = (((if i = 0 then (C.layout (A.arguments x)).1
        else (C.layout (A.arguments x)).2.1 : ℝ) : ℂ)) := by
    rw [flagComplexClock_real E (A.clockExpression i) (Y.clock i) hxE]
    have h := A.clock_identity x hxD i
    simpa [PrimitiveCertificate.clock] using (congrArg (fun z : ℝ => (z : ℂ)) h).symm
  have hvals : (fun j => (Y.bounded j).value (complexOrdinaryPart (complexify x))) =
      complexify (A.boundedArguments t) := by
    ext j
    rw [hordinary]
    exact (Y.bounded j).real_agreement t
      (Metric.ball_subset_ball (min_le_left _ _) htball)
  have hboundedLayout : C.layout (A.boundedArguments t) =
      (0, 0, (C.layout (A.arguments x)).2.2.1, (C.layout (A.arguments x)).2.2.2.1,
        (C.layout (A.arguments x)).2.2.2.2.1, (C.layout (A.arguments x)).2.2.2.2.2) := by
    rw [← A.bounded_identity x hxD]
    simp [PrimitiveCertificate.withoutClocks]
  have hcoeff : (mixedComplexLayout C (complexify (A.boundedArguments t))).2 =
      (mixedDirection (C.layout (A.arguments x))).2 := by
    rw [mixedComplexLayout_complexify, hboundedLayout]
    simp [mixedDirection]
  change ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) (complexify x),
      flagComplexClock E (A.clockExpression 1) (Y.clock 1) (complexify x)),
      (mixedComplexLayout C (fun j => (Y.bounded j).value
        (complexOrdinaryPart (complexify x)))).2) = _
  rw [hclock 0, hclock 1, hvals, hcoeff]
  simp [mixedDirection]

private theorem analyticOnNhd_mixedOutputJet (word : List (Fin a))
    (P : MixedFastPassage S) :
    AnalyticOnNhd ℂ (mixedOutputJet C (Function.uncurry P.output) word)
      (mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S) := by
  induction word with
  | nil => simpa [mixedOutputJet] using P.analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ
          (fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest))
          (mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S) :=
        ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest))
          (mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ
          (mixedDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest)) =
          (fun p => fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest) p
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

private theorem mixedOutputJet_real_identity (P : MixedFastPassage S) {y : Space a}
    (hy : y ∈ K.domain)
    (hclock : (mixedDirection (C.layout y)).1 ∈
      mixedFastClocks (P.threshold / 2) (P.offset / 2) 17)
    (hbox : (mixedDirection (C.layout y)).2 ∈ mixedFastOuterBox S) :
    ∀ word : List (Fin a),
      mixedOutputJet C (Function.uncurry P.output) word (mixedDirection (C.layout y)) =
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
    simp only [M, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hlayout]
    ext <;>
      simp only [mixedDirection, complexify, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
  have hdir (j : Fin a) : M (Pi.single j (1 : ℝ)) =
      mixedDirection (C.layout (Pi.single j 1)) := by rw [hM]
  have hT : 0 < P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hclocksOpen : IsOpen (mixedFastClocks (P.threshold / 2) (P.offset / 2) 17) :=
    isOpen_mixedFastClocks (by linarith) _ _
  have hboxOpen : IsOpen (mixedFastOuterBox S) := mixedFastOuterBox_open S
  let Q := mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S
  let U : Set (Space a) := K.domain ∩ M ⁻¹' Q
  have hQopen : IsOpen Q := hclocksOpen.prod hboxOpen
  have hU : IsOpen U := K.domain_open.inter (hQopen.preimage M.continuous)
  have hyU : y ∈ U := by
    refine ⟨hy, ?_⟩
    change M y ∈ Q
    change (M y).1 ∈ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ∧
      (M y).2 ∈ mixedFastOuterBox S
    rw [hM y]
    exact ⟨hclock, hbox⟩
  have hrealIdentity {z : Space a} (hz : z ∈ U) :
      (K.transfer z : ℂ) = Function.uncurry P.output (M z) := by
    rcases hz with ⟨hzK, hzQ⟩
    change (M z).1 ∈ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ∧
      (M z).2 ∈ mixedFastOuterBox S at hzQ
    rw [hM z] at hzQ
    have hid := P.real_identity a K C z hzK hzQ.1 hzQ.2
    simpa [mixedDirection, mixedKernelPoint, hM z] using hid
  have hjets : ∀ word : List (Fin a), ∀ z ∈ U,
      mixedOutputJet C (Function.uncurry P.output) word (M z) =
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
        have hanalytic := analyticOnNhd_mixedOutputJet (C := C) (K := K) rest P
        have hdiff : DifferentiableAt ℂ
            (mixedOutputJet C (Function.uncurry P.output) rest) (M z) :=
          (hanalytic (M z) hzparts.2).differentiableAt
        have hF : HasFDerivAt (mixedOutputJet C (Function.uncurry P.output) rest)
            (fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest) (M z)) (M z) :=
          hdiff.hasFDerivAt
        have hFr : HasFDerivAt (mixedOutputJet C (Function.uncurry P.output) rest)
            ((fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest) (M z)).restrictScalars ℝ)
            (M z) := hF.restrictScalars (𝕜 := ℝ)
        have hcomp := hFr.comp z M.hasFDerivAt
        have hchain : fderiv ℝ (fun z' : Space a =>
            mixedOutputJet C (Function.uncurry P.output) rest (M z')) z =
            ((fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest) (M z)).restrictScalars ℝ).comp M :=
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
            mixedOutputJet C (Function.uncurry P.output) rest (M z')) =ᶠ[nhds z]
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

/- Proof sketch. As `mixedCentral_real` (`MixedLayers/Pending/MixedRawJetFacts.lean`, comparable case). Let `x` be real in
the restricted real flag domain over `fastFreeDomain P κ`, so `x ∈ D.domain` (ordinary ball inside the ordinary domain,
free part in `D.freeDomain`) and `A.arguments x ∈ K.domain` (`A.admitted`). (1) Passage point of real points: for real
`y` near `x` in the real flag domain, `(fastChartData A).point (complexify y) = mixedDirection (C.layout (A.arguments y))`
(`A.clock_identity` with `PrimitiveCertificate.clock` of `.mixed` being the layout clocks, the clock extensions agree with
the real clock remainders at real points, `A.bounded_identity` and the bounded extensions agree at real points; the
layout is linear so `mixedComplexLayout` of real values is `mixedDirection` of the real layout). (2) For `v ∈ Space a`
near `A.arguments x` (an open set: `K.domain` is open, the clock and box conditions are open), `v ∈ K.domain`, its
clocks lie in the outer clocks (inner clocks of `x` by `fastCentral_real_mem`, then `mixedFastClocks_margin`) and its
kernel point lies in the outer box (`hbox` at `x`'s ordinary part and `mixedFastInnerBox ⊆ mixedFastOuterBox` with
openness), so `P.real_identity` gives `K.transfer v = output (mixedDirection (C.layout v))`. (3) Hence near
`A.arguments x`, `K.transfer = re ∘ Function.uncurry P.output ∘ mixedDirection ∘ C.layout` with `P.output` holomorphic
there, and by induction on `word` (chain rule: the real derivative of a holomorphic function composed with the
real-linear map `mixedDirection ∘ C.layout` in direction `Pi.single j 1` is its complex derivative in direction
`mixedDirection (C.layout (Pi.single j 1))`; the real jet agrees with the complex jet on the real points of a
neighbourhood) `independentJet word K.transfer (A.arguments x) = mixedOutputJet C (uncurry P.output) word
(mixedDirection (C.layout (A.arguments x)))`, which is real. -/
/-- At real points over the free domain the central value is the actual jet.
Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
theorem fastCentral_real (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ)
    (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S) :
    ∀ x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos) (fastFreeDomain P κ),
      fastCentralValue P A word (complexify x) = Complex.ofReal (independentJet word K.transfer (A.arguments x)) := by
  intro x hx
  let E := fastExtension D
  let E' := E.restrict κ.radius κ.radius_pos
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E'.radius := hx.1
  have hs : (fun j => x (Fin.natAdd n j)) ∈ fastFreeDomain P κ := hx.2
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain
    exact ⟨E'.ball_inside (Metric.ball_subset_closedBall htball),
      (interior_subset hs).1⟩
  have hy : A.arguments x ∈ K.domain := A.admitted x hxD
  have hpoint : (fastChartData A).point (complexify x) =
      mixedDirection (C.layout (A.arguments x)) := fastChartPoint_real (fastChartData A) κ hx
  have hcentral := fastCentral_real_mem P κ x hx
  have hclockInner : (mixedDirection (C.layout (A.arguments x))).1 ∈
      mixedFastClocks P.threshold P.offset 1 := by
    change complexOrdinaryPart (complexify x) ∈
        Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
      ((fastChartData A).point (complexify x)).1 ∈ mixedFastClocks P.threshold P.offset 1 at hcentral
    simpa [hpoint] using hcentral.2
  have hclockOuter : (mixedDirection (C.layout (A.arguments x))).1 ∈
      mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 :=
    mixedFastClocks_margin P.offset_large P.threshold_large
      (mixedDirection (C.layout (A.arguments x))).1 hclockInner
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have htcomplex : complexify t ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) := by
    apply complexify_mem_ball.mpr
    rw [Metric.mem_ball] at htball ⊢
    calc
      dist t b < E'.radius := htball
      _ ≤ κ.radius / 2 := min_le_right _ _
      _ < 2 * κ.radius := by linarith [κ.radius_pos]
  have hboxInner : (mixedDirection (C.layout (A.arguments x))).2 ∈ mixedFastInnerBox S := by
    have hb := hbox (complexify t) htcomplex
    have hpbox : ((fastChartData A).point (complexify x)).2 =
        fastCoefficientPoint (fastChartData A) (complexOrdinaryPart (complexify x)) := rfl
    have hb' : ((fastChartData A).point (complexify x)).2 ∈ mixedFastInnerBox S := by
      rw [hpbox, show complexOrdinaryPart (complexify x) = complexify t by ext j; rfl]
      exact hb
    simpa [hpoint] using hb'
  have hboxOuter : (mixedDirection (C.layout (A.arguments x))).2 ∈ mixedFastOuterBox S := by
    have hAmp : 0 < mixedFastPassageAmplitude (mixedRoomData S) := mixedFastPassageAmplitude_pos S
    have hState : 0 < S.stateRadius := S.stateRadius_positive
    have hParam : 0 < S.parameterRadius := S.parameterRadius_positive
    change _ ∧ _ ∧ _ ∧ _ at hboxInner
    change _ ∧ _ ∧ _ ∧ _
    rcases hboxInner with ⟨he, hd, hz, hη⟩
    exact ⟨lt_trans he (by nlinarith [hAmp]),
      lt_trans hd (by nlinarith [hAmp]),
      lt_trans hz (by nlinarith [hState]),
      lt_trans hη (by nlinarith [hParam])⟩
  have hjet := mixedOutputJet_real_identity P hy hclockOuter hboxOuter word
  simpa [fastCentralValue, hpoint] using hjet

end Hilbert16.MixedLayers

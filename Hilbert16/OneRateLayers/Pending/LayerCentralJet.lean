import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerCentralReal
/-!
# The central function is the actual kernel jet at real points
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R} {B : LayerLibrarySize N}
  {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
  {E : FlagChartExtension D}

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

private theorem layerComplexLayout_complexify (C : LayerCertificate K S) (x : Space a) :
    layerComplexLayout C (complexify x) =
      (((C.layout x).1 : ℂ), layerBoundedArguments C x) := by
  classical
  have hdecomp : x = ∑ j : Fin a, x j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single x).symm
  have hlayout : C.layout x = ∑ j : Fin a, x j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  let tail3 : Type := ℝ × Space S.ordinaryDimension
  let tail2 : Type := Space S.right.count × tail3
  let tail1 : Type := Space S.left.count × tail2
  let qCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ tail1
  let eCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (Space S.left.count) :=
    (ContinuousLinearMap.fst ℝ (Space S.left.count) tail2).comp
      (ContinuousLinearMap.snd ℝ ℝ tail1)
  let dCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (Space S.right.count) :=
    (ContinuousLinearMap.fst ℝ (Space S.right.count) tail3).comp
      ((ContinuousLinearMap.snd ℝ (Space S.left.count) tail2).comp
        (ContinuousLinearMap.snd ℝ ℝ tail1))
  let zCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Space S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℝ (Space S.right.count) tail3).comp
        ((ContinuousLinearMap.snd ℝ (Space S.left.count) tail2).comp
          (ContinuousLinearMap.snd ℝ ℝ tail1)))
  let ηCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (Space S.ordinaryDimension) :=
    (ContinuousLinearMap.snd ℝ ℝ (Space S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℝ (Space S.right.count) tail3).comp
        ((ContinuousLinearMap.snd ℝ (Space S.left.count) tail2).comp
          (ContinuousLinearMap.snd ℝ ℝ tail1)))
  have hcoord (T : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ) :
      ((T (C.layout x) : ℝ) : ℂ) =
        ∑ j, (x j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := by
    rw [hlayout, map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  let ctail3 : Type := ℂ × ComplexSpace S.ordinaryDimension
  let ctail2 : Type := ComplexSpace S.right.count × ctail3
  let ctail1 : Type := ComplexSpace S.left.count × ctail2
  let qOut : ℂ × LayerBoundedPoint S →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ctail1
  let eOut : ℂ × LayerBoundedPoint S →L[ℂ] ComplexSpace S.left.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count) ctail2).comp
      (ContinuousLinearMap.snd ℂ ℂ ctail1)
  let dOut : ℂ × LayerBoundedPoint S →L[ℂ] ComplexSpace S.right.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.right.count) ctail3).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail2).comp
        (ContinuousLinearMap.snd ℂ ℂ ctail1))
  let zOut : ℂ × LayerBoundedPoint S →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) ctail3).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail2).comp
          (ContinuousLinearMap.snd ℂ ℂ ctail1)))
  let ηOut : ℂ × LayerBoundedPoint S →L[ℂ] ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) ctail3).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail2).comp
          (ContinuousLinearMap.snd ℂ ℂ ctail1)))
  have hcomponent (Q : ℂ × LayerBoundedPoint S →L[ℂ] ℂ)
      (T : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ)
      (hdir : ∀ v, Q (layerDirection v) = (T v : ℂ)) :
      Q (layerComplexLayout C (complexify x)) =
        ∑ j, (x j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := by
    unfold layerComplexLayout
    rw [map_sum]
    simp only [complexify, map_smul, hdir, smul_eq_mul]
  apply Prod.ext
  · change qOut (layerComplexLayout C (complexify x)) = ((C.layout x).1 : ℂ)
    exact (hcomponent qOut qCLM (by intro v; simp [qOut, qCLM, layerDirection])).trans
      (hcoord qCLM).symm
  · apply Prod.ext
    · ext i
      change ((ContinuousLinearMap.proj i).comp eOut)
          (layerComplexLayout C (complexify x)) = (complexify ((C.layout x).2.1)) i
      simpa [complexify, eOut, eCLM, layerDirection, layerBoundedDirection] using
        (hcomponent ((ContinuousLinearMap.proj i).comp eOut)
          ((ContinuousLinearMap.proj i).comp eCLM) (by
            intro v
            simp [eOut, eCLM, layerDirection, layerBoundedDirection, complexify])).trans
          (hcoord ((ContinuousLinearMap.proj i).comp eCLM)).symm
    · apply Prod.ext
      · ext i
        change ((ContinuousLinearMap.proj i).comp dOut)
            (layerComplexLayout C (complexify x)) = (complexify ((C.layout x).2.2.1)) i
        simpa [complexify, dOut, dCLM, layerDirection, layerBoundedDirection] using
          (hcomponent ((ContinuousLinearMap.proj i).comp dOut)
            ((ContinuousLinearMap.proj i).comp dCLM) (by
              intro v
              simp [dOut, dCLM, layerDirection, layerBoundedDirection, complexify])).trans
            (hcoord ((ContinuousLinearMap.proj i).comp dCLM)).symm
      · apply Prod.ext
        · change zOut (layerComplexLayout C (complexify x)) =
            ((C.layout x).2.2.2.1 : ℂ)
          simpa [zOut, zCLM, layerDirection, layerBoundedDirection] using
            (hcomponent zOut zCLM (by
              intro v
              simp [zOut, zCLM, layerDirection, layerBoundedDirection, complexify])).trans
              (hcoord zCLM).symm
        · ext i
          change ((ContinuousLinearMap.proj i).comp ηOut)
              (layerComplexLayout C (complexify x)) = (complexify ((C.layout x).2.2.2.2)) i
          simpa [complexify, ηOut, ηCLM, layerDirection, layerBoundedDirection] using
            (hcomponent ((ContinuousLinearMap.proj i).comp ηOut)
              ((ContinuousLinearMap.proj i).comp ηCLM) (by
                intro v
                simp [ηOut, ηCLM, layerDirection, layerBoundedDirection, complexify])).trans
              (hcoord ((ContinuousLinearMap.proj i).comp ηCLM)).symm

private theorem flagScales_complexify_real (E : FlagChartExtension D)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have htdom : t ∈ D.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall htball)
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

theorem layerChartPoint_real (Y : LayerChartData A E)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    Y.point (complexify x) = layerComplexLayout C (complexify (A.arguments x)) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ _
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall htball), hx.2⟩
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    simp [complexOrdinaryPart, complexify, t]
  have hscales : flagScales E (complexify x) = complexify (D.scale x) :=
    flagScales_complexify_real E hx
  have hclockValue : flagComplexClock E (A.clockExpression 0) Y.clock (complexify x) =
      ((A.clockExpression 0).eval x : ℂ) := by
    unfold flagComplexClock
    rw [show complexOrdinaryPart (complexify x) = complexify t from hordinary]
    rw [hscales, Y.clock.real_agreement t htball]
    cases hc : A.clockExpression 0 with
    | primary i =>
        simp only [flagComplexClock, ClockExpression.eval, clockCoefficients,
          clockOrdinaryPart, PrimaryCombination.eval]
        simp only [complexify, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
        simp [t]
    | ordinary v =>
        simp [complexify, flagComplexClock, clockCoefficients, clockOrdinaryPart,
          ClockExpression.eval, hc, t]
  have hclock : (C.layout (A.arguments x)).1 = (A.clockExpression 0).eval x := by
    have h := A.clock_identity x hxD (0 : Fin 2)
    simpa [PrimitiveCertificate.clock] using h
  have hvals : (fun j => (Y.bounded j).value (complexOrdinaryPart (complexify x))) =
      complexify (A.boundedArguments t) := by
    ext j
    rw [hordinary]
    exact (Y.bounded j).real_agreement t htball
  have hboundedLayout : C.layout (A.boundedArguments t) =
      (0, (C.layout (A.arguments x)).2.1, (C.layout (A.arguments x)).2.2.1,
        (C.layout (A.arguments x)).2.2.2.1, (C.layout (A.arguments x)).2.2.2.2) := by
    rw [← A.bounded_identity x hxD]
    simp [PrimitiveCertificate.withoutClocks]
  change (flagComplexClock E (A.clockExpression 0) Y.clock (complexify x),
      (layerComplexLayout C (fun j => (Y.bounded j).value
        (complexOrdinaryPart (complexify x)))).2) = _
  rw [hclockValue, hvals]
  simp only [layerComplexLayout_complexify]
  simp [layerBoundedArguments, hboundedLayout, hclock]

private def complexifyRealCLM (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun j =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj j)

private theorem complexifyRealCLM_apply (d : ℕ) (x : Space d) :
    complexifyRealCLM d x = complexify x := by
  ext j
  simp [complexifyRealCLM, complexify]

private def layerLayoutCLM (C : LayerCertificate K S) :
    ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight
    (layerDirection (C.layout (Pi.single j 1)))

private theorem layerLayoutCLM_apply (C : LayerCertificate K S) (z : ComplexSpace a) :
    layerLayoutCLM C z = layerComplexLayout C z := by
  simp only [layerLayoutCLM, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    layerComplexLayout, Pi.smul_apply, smul_eq_mul]

private theorem layerPassageDomain_mem_layout (Φ : LayerComplexPassage B)
    (hC : B.Compatible C) {y : Space a} (hy : y ∈ K.domain) :
    layerComplexLayout C (complexify y) ∈ layerPassageDomain Φ := by
  classical
  have hadm := (C.admitted y).mp hy
  change C.threshold < (C.layout y).1 ∧
      ‖(C.layout y).2.1‖ < C.amplitude ∧
      ‖(C.layout y).2.2.1‖ < C.amplitude ∧
      |(C.layout y).2.2.2.1 - S.base.stateCenter| < C.inputRadius ∧
      ‖(C.layout y).2.2.2.2 - S.base.parameterCenter‖ < C.parameterSlack at hadm
  rcases hadm with ⟨hq, he, hd, hz, hη⟩
  have hbounded : layerBoundedArguments C y =
      (complexify ((C.layout y).2.1), complexify ((C.layout y).2.2.1),
        ((C.layout y).2.2.2.1 : ℂ), complexify ((C.layout y).2.2.2.2)) := by
    rcases hL : C.layout y with ⟨q, e, d, z, η⟩
    simp [layerBoundedArguments, hL]
  rw [layerComplexLayout_complexify]
  rw [hbounded]
  change (((C.layout y).1 : ℂ),
      (complexify ((C.layout y).2.1), complexify ((C.layout y).2.2.1),
        ((C.layout y).2.2.2.1 : ℂ), complexify ((C.layout y).2.2.2.2))) ∈
    clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)
  constructor
  · exact Φ.real_sector (C.layout y).1 (lt_of_le_of_lt hC.1 hq)
  · change ‖complexify ((C.layout y).2.1)‖ < 2 * B.amplitude ∧
      ‖complexify ((C.layout y).2.2.1)‖ < 2 * B.amplitude ∧
      ‖((C.layout y).2.2.2.1 : ℂ) - (S.base.stateCenter : ℂ)‖ < 2 * B.inputRadius ∧
      ‖complexify ((C.layout y).2.2.2.2) - complexify S.base.parameterCenter‖ <
        2 * B.parameterRadius
    rw [norm_complexify_layer, norm_complexify_layer,
      complexify_sub_layer, norm_complexify_layer]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hamp := hC.2.1
    have hin := hC.2.2.1
    have hpar := hC.2.2.2
    constructor
    · linarith [he, hamp, B.amplitude_positive]
    constructor
    · linarith [hd, hamp, B.amplitude_positive]
    constructor
    · linarith [hz, hin, B.input_positive]
    · linarith [hη, hpar, B.parameter_positive]

private theorem analyticOnNhd_layerComplexJet (Φ : LayerComplexPassage B)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ (layerComplexJet Φ C word) (layerPassageDomain Φ) := by
  induction word with
  | nil =>
      simpa [layerComplexJet, layerPassageDomain] using Φ.analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (layerComplexJet Φ C rest))
          (layerPassageDomain Φ) := ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (layerDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (layerComplexJet Φ C rest)) (layerPassageDomain Φ) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (layerDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ
          (layerDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (layerComplexJet Φ C rest)) =
          (fun p => fderiv ℂ (layerComplexJet Φ C rest) p
            (layerDirection (C.layout (Pi.single j 1)))) := rfl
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

/-- The complex layout at a real point has the original clock and
bounded arguments. -/
theorem layerComplexLayout_on_real_point (C : LayerCertificate K S) (x : Space a) :
    layerComplexLayout C (complexify x) = (((C.layout x).1 : ℂ), layerBoundedArguments C x) :=
  layerComplexLayout_complexify C x

/-- On a compatible independent box the complex passage differentiates
the actual real kernel transfer in its original ambient directions. -/
theorem layerComplexJet_real_of_compatible (Φ : LayerComplexPassage B) (hC : B.Compatible C) :
    ∀ w : List (Fin a), ∀ y : Space a, y ∈ K.domain →
      layerComplexJet Φ C w (layerComplexLayout C (complexify y)) =
        (independentJet w K.transfer y : ℂ) := by
  intro w
  induction w with
  | nil =>
      intro y hy
      rw [layerComplexLayout_complexify]
      simpa [layerComplexJet, layerClock, independentJet] using
        (Φ.real_identity a K C hC y hy).symm
  | cons j rest ih =>
      intro y hy
      let p : ℂ × LayerBoundedPoint S := layerComplexLayout C (complexify y)
      let I : Space a →L[ℝ] ComplexSpace a := complexifyRealCLM a
      let L : ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S := layerLayoutCLM C
      let M : Space a →L[ℝ] ℂ × LayerBoundedPoint S := L.restrictScalars ℝ ∘L I
      have hMapply (u : Space a) : M u = layerComplexLayout C (complexify u) := by
        simp [M, L, I, layerLayoutCLM_apply, complexifyRealCLM_apply]
      have hpM : M y = p := by
        simp [p, hMapply]
      have hpdom : p ∈ layerPassageDomain Φ := by
        simpa [p] using layerPassageDomain_mem_layout Φ hC hy
      have hanalytic := analyticOnNhd_layerComplexJet (C := C) Φ rest p hpdom
      have hdiff : DifferentiableAt ℂ (layerComplexJet Φ C rest) p :=
        hanalytic.differentiableAt
      have hF : HasFDerivAt (layerComplexJet Φ C rest)
          (fderiv ℂ (layerComplexJet Φ C rest) p) p := hdiff.hasFDerivAt
      have hFr : HasFDerivAt (layerComplexJet Φ C rest)
          ((fderiv ℂ (layerComplexJet Φ C rest) p).restrictScalars ℝ) (M y) :=
        hpM.symm ▸ hF.restrictScalars (𝕜 := ℝ)
      have hcomp := hFr.comp y M.hasFDerivAt
      have hfun : (fun z : Space a =>
          layerComplexJet Φ C rest (layerComplexLayout C (complexify z))) =
          (layerComplexJet Φ C rest ∘ M) := by
        funext z
        simp only [Function.comp_apply, hMapply]
      have hchain : fderiv ℝ (fun z : Space a =>
          layerComplexJet Φ C rest (layerComplexLayout C (complexify z))) y =
          ((fderiv ℂ (layerComplexJet Φ C rest) p).restrictScalars ℝ).comp M := by
        rw [hfun, hcomp.fderiv]
      have heq : (fun z : Space a =>
          layerComplexJet Φ C rest (layerComplexLayout C (complexify z))) =ᶠ[𝓝 y]
          (fun z => ((independentJet rest K.transfer z : ℝ) : ℂ)) := by
        filter_upwards [K.domain_open.mem_nhds hy] with z hz
        exact ih z hz
      have hrealJetDiff : DifferentiableAt ℝ (independentJet rest K.transfer) y :=
        (analyticOnNhd_independentJet_real rest y hy).differentiableAt
      have hcastComp := (Complex.ofRealCLM.hasFDerivAt).comp y hrealJetDiff.hasFDerivAt
      have hcast : fderiv ℝ (fun z : Space a =>
          ((independentJet rest K.transfer z : ℝ) : ℂ)) y =
          (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
            (fderiv ℝ (independentJet rest K.transfer) y) := by
        have hcastfun : (fun z : Space a =>
            ((independentJet rest K.transfer z : ℝ) : ℂ)) =
            (Complex.ofRealCLM ∘ independentJet rest K.transfer) := rfl
        rw [hcastfun, hcastComp.fderiv]
      have hfdEq := heq.fderiv_eq (𝕜 := ℝ)
      have hdir : M (Pi.single j (1 : ℝ) : Space a) =
          layerDirection (C.layout (Pi.single j 1)) := by
        rw [hMapply, layerComplexLayout_complexify]
        simp [layerDirection, layerBoundedArguments, layerBoundedDirection]
      have hderivValue := congrArg
        (fun T : Space a →L[ℝ] ℂ => T (Pi.single j (1 : ℝ))) hfdEq
      rw [hchain, hcast] at hderivValue
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        hdir, Complex.ofRealCLM_apply] at hderivValue
      simpa only [layerComplexJet, independentJet] using hderivValue

/-- At real packet points the central function of a compatible layer jet is the actual kernel jet. -/
theorem layerCentral_real (Φ : LayerComplexPassage B) (hC : B.Compatible C)
    (Y : LayerChartData A E) (word : List (Fin a)) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E D.freeDomain) :
    layerComplexJet Φ C word (Y.point (complexify x)) =
      (independentJet word K.transfer (A.arguments x) : ℂ) := by
  have hxD : x ∈ D.domain := by
    let t : Space n := fun j => x (Fin.castAdd k j)
    change t ∈ D.ordinaryDomain ∧ _
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall hx.1), hx.2⟩
  rw [layerChartPoint_real Y hx]
  exact layerComplexJet_real_of_compatible Φ hC word (A.arguments x) (A.admitted x hxD)

end Hilbert16.OneRateLayers

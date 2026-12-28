import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerCentralJet
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralReal
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The central function is the actual kernel jet at real points

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S} {B : StableLibrarySize N}
  {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
  {E : FlagChartExtension D}

/- Proof sketch. As in Pending/StableCentralReal.lean, `Y.point (complexify x) = stableComplexLayout C (complexify (A.arguments x))` with real clock and bounded components. On the open set `K.domain` (containing `A.arguments x` by `A.admitted`), `Φ.real_identity` gives `(K.transfer y : ℂ) = Φ.output (stableComplexLayout C (complexify y))`, a holomorphic function of `stableComplexLayout C (complexify y)` (Φ.analytic on the passage domain, which contains these points by the real-sector argument). By induction on `word`: the real derivative of `y ↦ G (L (complexify y))` (G holomorphic, L complex linear) in direction `Pi.single j 1` is `fderiv ℂ G (L (complexify y)) (L (Pi.single j 1))`, and `L (Pi.single j 1) = stableDirection (C.layout (Pi.single j 1))`; the complexified real jet equals the complex jet on the open set, so derivatives of both sides agree (`Complex.ofRealCLM`, `HasFDerivAt.comp`, `Filter.EventuallyEq.fderiv_eq`). -/

private theorem stableFlagScaleVector_eq_fixed (F : FlagSignature m k)
    (background : ComplexSpace m) (free : ComplexSpace k) (Z : Fin m → ℂ)
    (hfixed : flagScaleStep F background free Z = Z) :
    flagScaleVector F background free = Z := by
  classical
  unfold flagScaleVector
  funext i
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      ((flagScaleStep F background free)^[d] 0) ⟨v, hv⟩ = Z ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply']
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · have hfix := congrFun hfixed (⟨v, hv⟩ : Fin m)
          simpa [flagScaleStep, hfree] using hfix
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) *
                (((flagScaleStep F background free)^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * Z j) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hstep : m - j.val ≤ d' := by omega
              have hmeasure' : m - j.val < μ := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          have hfix := congrFun hfixed (⟨v, hv⟩ : Fin m)
          simpa [flagScaleStep, hfree, hsum] using hfix
  exact hcoord (m - i.val) i.val i.isLt rfl m (by omega)

private theorem stableFlagScales_real_at {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hs : s ∈ D.freeDomain := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  have hordinary : t ∈ D.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall ht)
  have hbackground : E.background (complexify t) = complexify (D.background t) := by
    funext i
    exact E.real_agreement t ht i
  have hfree : ∀ l, D.scale x (F.freeNode l) = s l := by
    intro l
    rw [← hsplit]
    exact D.free_identity t hordinary s hs l
  have hfixed :
      flagScaleStep F (E.background (complexify t)) (complexify s)
        (complexify (D.scale x)) = complexify (D.scale x) := by
    funext i
    by_cases hnode : i ∈ Set.range F.freeNode
    · let l : Fin k := Classical.choose hnode
      have hl : F.freeNode l = i := by simpa [l] using Classical.choose_spec hnode
      have hval : D.scale x i = s l := by
        rw [← hl]
        exact hfree l
      simp only [flagScaleStep, dite_eq_left hnode]
      rw [show Classical.choose hnode = l from rfl]
      change (s l : ℂ) = (D.scale x i : ℂ)
      rw [hval]
    · have hdep := D.dependency t hordinary s hs i hnode
      have hdepX : Real.log (D.scale x i) =
          ∑ j, F.coefficient i j * D.scale x j + D.background t i := by
        simpa [hsplit] using hdep
      have hposx : 0 < D.scale x i := by
        rw [← hsplit]
        exact D.positive t hordinary s hs i
      have hsum :
          (∑ j, (F.coefficient i j : ℂ) * (D.scale x j : ℂ)) =
            ((∑ j, F.coefficient i j * D.scale x j : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hexp :
          Complex.exp
              ((∑ j, (F.coefficient i j : ℂ) * (D.scale x j : ℂ)) +
                E.background (complexify t) i) = (D.scale x i : ℂ) := by
        rw [hsum, hbackground]
        simp only [complexify]
        have hcast := congrArg (fun r : ℝ => (r : ℂ)) hdepX
        rw [← Complex.ofReal_add, ← hcast, ← Complex.ofReal_exp,
          Real.exp_log hposx]
      simpa [flagScaleStep, hnode, complexify] using hexp
  rw [show flagScales E (complexify x) =
      flagScaleVector F (E.background (complexOrdinaryPart (complexify x)))
        (complexFreePart (complexify x)) from rfl]
  have hparts : complexOrdinaryPart (complexify x) = complexify t := by
    funext i
    rfl
  have hfreeparts : complexFreePart (complexify x) = complexify s := by
    funext i
    rfl
  rw [hparts, hfreeparts, hbackground]
  exact stableFlagScaleVector_eq_fixed F (complexify (D.background t)) (complexify s)
    (complexify (D.scale x)) (by simpa [hbackground] using hfixed)

private def stableComplexifyRealCLM (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)

private theorem stableComplexifyRealCLM_apply (d : ℕ) (x : Space d) :
    stableComplexifyRealCLM d x = complexify x := by
  ext i
  simp [stableComplexifyRealCLM, complexify]

private theorem stableComplexLayout_complexify (C : StableCertificate K S) (x : Space a) :
    stableComplexLayout C (complexify x) =
      ((stableClock C x : ℂ), stableBoundedArguments C x) := by
  classical
  have hdecomp : x = ∑ j : Fin a, x j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single x).symm
  have hlayout : C.layout x = ∑ j : Fin a, x j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  let tail : Type := ℝ × Space S.ordinaryDimension
  let qCLM : StableArguments S.ordinaryDimension →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ tail
  let tailCLM : StableArguments S.ordinaryDimension →L[ℝ] tail :=
    ContinuousLinearMap.snd ℝ ℝ tail
  let vCLM : StableArguments S.ordinaryDimension →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Space S.ordinaryDimension)).comp tailCLM
  let ηCLM : StableArguments S.ordinaryDimension →L[ℝ] Space S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℝ ℝ (Space S.ordinaryDimension)).comp tailCLM
  have hcoord (T : StableArguments S.ordinaryDimension →L[ℝ] ℝ) :
      ((T (C.layout x) : ℝ) : ℂ) =
        ∑ j, (x j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := by
    rw [hlayout, map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Prod.ext
  · simp only [stableComplexLayout, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      stableDirection, Pi.smul_apply, smul_eq_mul]
    change ∑ j, (x j : ℂ) * ((C.layout (Pi.single j 1)).1 : ℂ) =
      ((C.layout x).1 : ℂ)
    exact (hcoord qCLM).symm
  · apply Prod.ext
    · simp only [stableComplexLayout, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
        stableDirection, Pi.smul_apply, smul_eq_mul]
      change ∑ j, (x j : ℂ) * ((C.layout (Pi.single j 1)).2.1 : ℂ) =
        ((C.layout x).2.1 : ℂ)
      exact (hcoord vCLM).symm
    · ext i
      simp only [stableComplexLayout, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
        stableDirection, Pi.smul_apply, smul_eq_mul]
      change ∑ j, (x j : ℂ) * ((C.layout (Pi.single j 1)).2.2 i : ℂ) =
        ((C.layout x).2.2 i : ℂ)
      exact (hcoord ((ContinuousLinearMap.proj i).comp ηCLM)).symm

private theorem stableFlagComplexClock_real_at {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c))
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagComplexClock E c o (complexify x) = (c.eval x : ℂ) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by
    funext j
    rfl
  have hscales := stableFlagScales_real_at E hx
  cases c with
  | primary i =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
        ClockExpression.eval, PrimaryCombination.eval, hordpart, hscales,
        o.real_agreement t ht, Complex.ofReal_sum, Complex.ofReal_mul, t, complexify]
  | ordinary v =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
        ClockExpression.eval, hordpart, o.real_agreement t ht, t]

private def stableLayoutCLM (C : StableCertificate K S) :
    ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight
    (stableDirection (C.layout (Pi.single j 1)))

private theorem stableLayoutCLM_apply (C : StableCertificate K S) (z : ComplexSpace a) :
    stableLayoutCLM C z = stableComplexLayout C z := by
  simp only [stableLayoutCLM, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    stableComplexLayout, Pi.smul_apply, smul_eq_mul]

private theorem stablePassageDomain_mem_layout (Φ : StableComplexPassage B)
    (hC : B.Compatible C) {y : Space a} (hy : y ∈ K.domain) :
    stableComplexLayout C (complexify y) ∈ stablePassageDomain Φ := by
  have hadm := (C.admitted y).mp hy
  change C.threshold < (C.layout y).1 ∧ |(C.layout y).2.1| < C.amplitude ∧
      ‖(C.layout y).2.2 - S.parameterCenter‖ < C.parameterSlack at hadm
  rcases hadm with ⟨hq, hv, hη⟩
  have hbounded : stableBoundedArguments C y =
      (((C.layout y).2.1 : ℂ), complexify (C.layout y).2.2) := by
    rcases hL : C.layout y with ⟨q, v, η⟩
    simp [stableBoundedArguments, hL]
  rw [stableComplexLayout_complexify, hbounded]
  change ((C.layout y).1 : ℂ) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope ∧
    (‖((C.layout y).2.1 : ℂ)‖ < 2 * B.inputRadius ∧
      ‖complexify ((C.layout y).2.2) - complexify S.parameterCenter‖ <
        2 * B.parameterRadius)
  refine ⟨?_, ?_⟩
  · exact Φ.real_sector (C.layout y).1 (lt_of_le_of_lt hC.1 hq)
  · rw [Complex.norm_real, Real.norm_eq_abs, complexify_sub_layer, norm_complexify_layer]
    exact ⟨by linarith [hv, hC.2.1, B.input_positive],
      by linarith [hη, hC.2.2, B.parameter_positive]⟩

private theorem analyticOnNhd_stableComplexJet (Φ : StableComplexPassage B)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ (stableComplexJet Φ C word) (stablePassageDomain Φ) := by
  induction word with
  | nil =>
      simpa [stableComplexJet, stablePassageDomain] using Φ.analytic
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (stableComplexJet Φ C rest))
          (stablePassageDomain Φ) := ih.fderiv
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ
              (stableDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (stableComplexJet Φ C rest)) (stablePassageDomain Φ) :=
        (ContinuousLinearMap.apply ℂ ℂ
          (stableDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      have heq : ((ContinuousLinearMap.apply ℂ ℂ
          (stableDirection (C.layout (Pi.single j 1)))) ∘
            fderiv ℂ (stableComplexJet Φ C rest)) =
          (fun p => fderiv ℂ (stableComplexJet Φ C rest) p
            (stableDirection (C.layout (Pi.single j 1)))) := rfl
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

private theorem stableChartPoint_real (Y : StableChartData A E)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    Y.point (complexify x) = stableComplexLayout C (complexify (A.arguments x)) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have htball : t ∈ Metric.ball b E.radius := hx.1
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ _
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall htball), hx.2⟩
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    funext j
    simp [complexOrdinaryPart, complexify, t]
  have hscales : flagScales E (complexify x) = complexify (D.scale x) :=
    stableFlagScales_real_at E hx
  have hclockValue : flagComplexClock E (A.clockExpression 0) Y.clock (complexify x) =
      ((A.clockExpression 0).eval x : ℂ) := by
    unfold flagComplexClock
    rw [show complexOrdinaryPart (complexify x) = complexify t from hordinary]
    rw [hscales, Y.clock.real_agreement t htball]
    cases hc : A.clockExpression 0 with
    | primary i =>
        simp only [clockCoefficients, clockOrdinaryPart, ClockExpression.eval,
          PrimaryCombination.eval]
        simp only [complexify, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
        simp [t]
    | ordinary v =>
        simp [complexify, flagComplexClock, clockCoefficients, clockOrdinaryPart,
          ClockExpression.eval, hc, t]
  have hclock : (C.layout (A.arguments x)).1 = (A.clockExpression 0).eval x := by
    have h := A.clock_identity x hxD (0 : Fin 2)
    simpa [PrimitiveCertificate.clock, stableClock] using h
  have hvals : (fun j => (Y.bounded j).value (complexOrdinaryPart (complexify x))) =
      complexify (A.boundedArguments t) := by
    funext j
    rw [hordinary]
    exact (Y.bounded j).real_agreement t htball
  have hboundedLayout : C.layout (A.boundedArguments t) =
      (0, (C.layout (A.arguments x)).2.1, (C.layout (A.arguments x)).2.2) := by
    rw [← A.bounded_identity x hxD]
    simp [PrimitiveCertificate.withoutClocks]
  change (flagComplexClock E (A.clockExpression 0) Y.clock (complexify x),
      (stableComplexLayout C (fun j => (Y.bounded j).value
        (complexOrdinaryPart (complexify x)))).2) = _
  rw [hclockValue, hvals]
  rw [stableComplexLayout_complexify C (A.boundedArguments t),
    stableComplexLayout_complexify C (A.arguments x)]
  simp [stableBoundedArguments, stableClock, hboundedLayout, hclock]

/-- At real packet points the central function of a compatible stable jet is the actual kernel jet. -/
theorem stableCentral_real (Φ : StableComplexPassage B) (hC : B.Compatible C)
    (Y : StableChartData A E) (word : List (Fin a)) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain E D.freeDomain) :
    stableComplexJet Φ C word (Y.point (complexify x)) =
      (independentJet word K.transfer (A.arguments x) : ℂ) := by
  have hxD : x ∈ D.domain := by
    let t : Space n := fun j => x (Fin.castAdd k j)
    change t ∈ D.ordinaryDomain ∧ _
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall hx.1), hx.2⟩
  have hjets : ∀ w : List (Fin a), ∀ y : Space a, y ∈ K.domain →
      stableComplexJet Φ C w (stableComplexLayout C (complexify y)) =
        ((independentJet w K.transfer y : ℝ) : ℂ) := by
    intro w
    induction w with
    | nil =>
        intro y hy
        rw [stableComplexLayout_complexify]
        simpa [stableComplexJet, stableClock, independentJet] using
          (Φ.real_identity a K C hC y hy).symm
    | cons j rest ih =>
        intro y hy
        let p : ℂ × StableBoundedPoint S := stableComplexLayout C (complexify y)
        let I : Space a →L[ℝ] ComplexSpace a := stableComplexifyRealCLM a
        let L : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S := stableLayoutCLM C
        let M : Space a →L[ℝ] ℂ × StableBoundedPoint S := L.restrictScalars ℝ ∘L I
        have hMapply (u : Space a) : M u = stableComplexLayout C (complexify u) := by
          simp [M, L, I, stableLayoutCLM_apply, stableComplexifyRealCLM_apply]
        have hpM : M y = p := by
          simp [p, hMapply]
        have hpdom : p ∈ stablePassageDomain Φ := by
          simpa [p] using stablePassageDomain_mem_layout Φ hC hy
        have hanalytic := analyticOnNhd_stableComplexJet (C := C) Φ rest p hpdom
        have hdiff : DifferentiableAt ℂ (stableComplexJet Φ C rest) p :=
          hanalytic.differentiableAt
        have hF : HasFDerivAt (stableComplexJet Φ C rest)
            (fderiv ℂ (stableComplexJet Φ C rest) p) p := hdiff.hasFDerivAt
        have hFr : HasFDerivAt (stableComplexJet Φ C rest)
            ((fderiv ℂ (stableComplexJet Φ C rest) p).restrictScalars ℝ) (M y) :=
          hpM.symm ▸ hF.restrictScalars (𝕜 := ℝ)
        have hcomp := hFr.comp y M.hasFDerivAt
        have hfun : (fun z : Space a =>
            stableComplexJet Φ C rest (stableComplexLayout C (complexify z))) =
            (stableComplexJet Φ C rest ∘ M) := by
          funext z
          simp only [Function.comp_apply, hMapply]
        have hchain : fderiv ℝ (fun z : Space a =>
            stableComplexJet Φ C rest (stableComplexLayout C (complexify z))) y =
            ((fderiv ℂ (stableComplexJet Φ C rest) p).restrictScalars ℝ).comp M := by
          rw [hfun, hcomp.fderiv]
        have heq : (fun z : Space a =>
            stableComplexJet Φ C rest (stableComplexLayout C (complexify z))) =ᶠ[𝓝 y]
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
            stableDirection (C.layout (Pi.single j 1)) := by
          rw [hMapply, stableComplexLayout_complexify]
          rfl
        have hderivValue := congrArg
          (fun T : Space a →L[ℝ] ℂ => T (Pi.single j (1 : ℝ))) hfdEq
        rw [hchain, hcast] at hderivValue
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          hdir, Complex.ofRealCLM_apply] at hderivValue
        simpa only [stableComplexJet, independentJet] using hderivValue
  rw [stableChartPoint_real Y hx]
  exact hjets word (A.arguments x) (A.admitted x hxD)

end Hilbert16.OneRateLayers

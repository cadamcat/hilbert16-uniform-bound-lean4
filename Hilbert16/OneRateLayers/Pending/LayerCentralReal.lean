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
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagRealLogValue
/-!
# Real packet points lie in the central domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem complexify_real_sum {ι n : ℕ} (c : Fin ι → ℝ)
    (f : Fin ι → Space n) :
    ∑ j, (c j : ℂ) • complexify (f j) = complexify (∑ j, c j • f j) := by
  funext i
  simp [complexify, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem complexify_norm_eq {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem flagScaleVector_eq_fixed {m k : ℕ} (F : FlagSignature m k)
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

private theorem flagScales_real_at {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hs : s ∈ D.freeDomain := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  have hordinary : t ∈ D.ordinaryDomain := by
    apply E.ball_inside
    exact Metric.ball_subset_closedBall ht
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
  exact flagScaleVector_eq_fixed F (complexify (D.background t)) (complexify s)
    (complexify (D.scale x)) (by simpa [hbackground] using hfixed)

private theorem flagComplexClock_real_at {m n k : ℕ} {F : FlagSignature m k}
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
  have hscales := flagScales_real_at E hx
  cases c with
  | primary i =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
        ClockExpression.eval, PrimaryCombination.eval, hordpart, hscales,
        o.real_agreement t ht, Complex.ofReal_sum, Complex.ofReal_mul, t, complexify]
  | ordinary v =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
        ClockExpression.eval, hordpart, o.real_agreement t ht, t]

private theorem layerComplexLayout_real {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (y : Space a) :
    layerComplexLayout C (complexify y) =
      ((layerClock C y : ℂ), layerBoundedArguments C y) := by
  classical
  have hdecomp : y = ∑ j, y j • (Pi.single j (1 : ℝ)) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hmap : C.layout y = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
    calc
      C.layout y = C.layout (∑ j, y j • (Pi.single j (1 : ℝ))) :=
        congrArg C.layout hdecomp
      _ = ∑ j, C.layout (y j • (Pi.single j (1 : ℝ))) := map_sum C.layout _ _
      _ = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact C.layout.map_smul (y j) (Pi.single j (1 : ℝ))
  apply Prod.ext
  · simp [layerComplexLayout, layerDirection, layerClock, hmap, Prod.fst_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, complexify]
  · simp only [layerComplexLayout, Prod.snd_sum, layerDirection, layerBoundedDirection,
      layerBoundedArguments, complexify]
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
      exact complexify_real_sum (fun j => y j)
        (fun j => (C.layout (Pi.single j (1 : ℝ))).2.1)
    · apply Prod.ext
      · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
        exact complexify_real_sum (fun j => y j)
          (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.1)
      · apply Prod.ext
        · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
          simp [Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
        · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
          exact complexify_real_sum (fun j => y j)
            (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.2.2)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R} {B : LayerLibrarySize N}
  {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
  {E : FlagChartExtension D}

/- Proof sketch. Let `t, S` be the ordinary and free parts (`x ∈ D.domain`: `E.ball_inside`). Ordinary domain: `E.ball_domain`, `Y.clock.ball_domain`, `(Y.bounded j).ball_domain`. Real values: `flagScales E (complexify x) = complexify (D.scale x)` (triangular uniqueness as in `flagLogarithms_real`, or prove the scale system directly with `D.dependency`, `D.free_identity`, `E.real_agreement`); so the complex clock is the real clock `(A.clockExpression 0).eval x` (cases on the clock expression; `Y.clock.real_agreement`), which equals `layerClock C (A.arguments x)` (`A.clock_identity`, `PrimitiveCertificate.clock`). `A.admitted x` and `C.admitted` give `C.threshold < clock` and the box bounds; `hC : B.Compatible C` gives `B.threshold ≤ C.threshold` and the radii; `Φ.real_sector` gives the sector. Bounded part: `(Y.bounded j).real_agreement`, `A.bounded_identity`, `PrimitiveCertificate.withoutClocks` for `.layer` and `C.layout.apply_symm_apply`; `layerComplexLayout C (complexify y) = (layerClock .., layerBoundedArguments C y)` for real `y` by linearity of `C.layout` (`map_sum`, `Finset.univ_sum_single`). -/
/-- A complexified real packet point lies in the central domain of a compatible layer jet. -/
theorem complexify_mem_layerCentralDomain (Φ : LayerComplexPassage B) (hC : B.Compatible C)
    (Y : LayerChartData A E) {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    complexify x ∈ layerCentralDomain Φ Y := by
  classical
  rcases hC with ⟨hBthreshold, hBamplitude, hBinput, hBparameter⟩
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by
    funext j
    rfl
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain
    exact ⟨E.ball_inside (Metric.ball_subset_closedBall ht), hx.2⟩
  have hclockId : layerClock C (A.arguments x) = (A.clockExpression 0).eval x := by
    simpa [PrimitiveCertificate.clock, layerClock] using A.clock_identity x hxD 0
  have hclockExt :
      flagComplexClock E (A.clockExpression 0) Y.clock (complexify x) =
        ((A.clockExpression 0).eval x : ℂ) :=
    flagComplexClock_real_at E (A.clockExpression 0) Y.clock hx
  have hclock :
      flagComplexClock E (A.clockExpression 0) Y.clock (complexify x) =
        (layerClock C (A.arguments x) : ℂ) := by
    rw [hclockExt]
    exact congrArg (fun q : ℝ => (q : ℂ)) hclockId.symm
  let y : Space a := A.arguments x
  let q : ℝ := (C.layout y).1
  let e : Space S.left.count := (C.layout y).2.1
  let d : Space S.right.count := (C.layout y).2.2.1
  let z : ℝ := (C.layout y).2.2.2.1
  let η : Space S.ordinaryDimension := (C.layout y).2.2.2.2
  have hyK : y ∈ K.domain := A.admitted x hxD
  have hfields := (C.admitted y).mp hyK
  change C.threshold < q ∧ ‖e‖ < C.amplitude ∧ ‖d‖ < C.amplitude ∧
    |z - S.base.stateCenter| < C.inputRadius ∧
      ‖η - S.base.parameterCenter‖ < C.parameterSlack at hfields
  rcases hfields with ⟨hq, he, hd, hz, hη⟩
  have hboundedLayout :
      layerBoundedArguments C (A.boundedArguments t) = layerBoundedArguments C y := by
    have hrest : (C.layout (A.boundedArguments t)).2 = (C.layout y).2 := by
      rw [← A.bounded_identity x hxD]
      simp [PrimitiveCertificate.withoutClocks, y]
    simp [layerBoundedArguments, hrest]
  have hBq : B.threshold < q := lt_of_le_of_lt hBthreshold hq
  have hsector : (layerClock C y : ℂ) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope := by
    simpa [layerClock, q] using Φ.real_sector q hBq
  have hbox : layerBoundedArguments C y ∈
      layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
    change ‖complexify e‖ < 3 / 2 * B.amplitude ∧ ‖complexify d‖ < 3 / 2 * B.amplitude ∧
      ‖(z : ℂ) - (S.base.stateCenter : ℂ)‖ < 3 / 2 * B.inputRadius ∧
        ‖complexify η - complexify S.base.parameterCenter‖ < 3 / 2 * B.parameterRadius
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        ‖complexify e‖ = ‖e‖ := complexify_norm_eq e
        _ < C.amplitude := he
        _ ≤ B.amplitude := hBamplitude
        _ < 3 / 2 * B.amplitude := by linarith [B.amplitude_positive]
    · calc
        ‖complexify d‖ = ‖d‖ := complexify_norm_eq d
        _ < C.amplitude := hd
        _ ≤ B.amplitude := hBamplitude
        _ < 3 / 2 * B.amplitude := by linarith [B.amplitude_positive]
    · calc
        ‖(z : ℂ) - (S.base.stateCenter : ℂ)‖ = |z - S.base.stateCenter| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ < C.inputRadius := hz
        _ ≤ B.inputRadius := hBinput
        _ < 3 / 2 * B.inputRadius := by linarith [B.input_positive]
    · have hηeq : complexify η - complexify S.base.parameterCenter =
          complexify (η - S.base.parameterCenter) := by
        funext j
        simp [complexify]
      rw [hηeq, complexify_norm_eq]
      calc
        ‖η - S.base.parameterCenter‖ < C.parameterSlack := hη
        _ ≤ B.parameterRadius := hBparameter
        _ < 3 / 2 * B.parameterRadius := by linarith [B.parameter_positive]
  have hbounded :
      (fun j => (Y.bounded j).value (complexOrdinaryPart (complexify x))) =
        complexify (A.boundedArguments t) := by
    funext j
    rw [hordpart]
    exact (Y.bounded j).real_agreement t ht
  have hpoint : Y.point (complexify x) =
      ((layerClock C y : ℂ), layerBoundedArguments C y) := by
    dsimp [LayerChartData.point]
    rw [hclock, hbounded, layerComplexLayout_real, hboundedLayout]
  have hordinary : complexOrdinaryPart (complexify x) ∈ Y.ordinaryDomain := by
    rw [hordpart]
    simp only [LayerChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter]
    repeat' constructor
    · exact E.ball_domain t ht
    · exact Y.clock.ball_domain t ht
    · intro j
      exact (Y.bounded j).ball_domain t ht
  change complexOrdinaryPart (complexify x) ∈ Y.ordinaryDomain ∧
    Y.point (complexify x) ∈
      clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)
  refine ⟨hordinary, ?_⟩
  rw [hpoint]
  exact ⟨hsector, hbox⟩

end Hilbert16.OneRateLayers

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.SmallTreeReal
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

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
          simp only [T, flagScaleStep, hfreei, ↓reduceDIte]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, hfreei, ↓reduceDIte]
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
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul]

theorem smallCentralReal_chartPoint_real {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (Y : MixedChartData A (fastExtension D))
    (κ : MixedSmallConstants g G) {x : Space (n + k)}
    (hx : x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos)
      (smallFreeDomain P κ)) :
    Y.point (complexify x) = mixedDirection (C.layout (A.arguments x)) := by
  classical
  let E := fastExtension D
  let E' := E.restrict κ.radius κ.radius_pos
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have htball : t ∈ Metric.ball b E'.radius := hx.1
  have hs : s ∈ smallFreeDomain P κ := hx.2
  have hsD : s ∈ D.freeDomain := (interior_subset hs).1
  have hxE : x ∈ flagRealDomain E D.freeDomain := by
    exact ⟨Metric.ball_subset_ball (min_le_left _ _) htball, hsD⟩
  have hxD : x ∈ D.domain := by
    change t ∈ D.ordinaryDomain ∧ s ∈ D.freeDomain
    exact ⟨E'.ball_inside (Metric.ball_subset_closedBall htball), hsD⟩
  have hordinary : complexOrdinaryPart (complexify x) = complexify t := by
    ext j
    rfl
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

theorem smallCentralReal_isOpen_clocks (S : MixedSpec) {T : ℝ} (hT : 0 ≤ T) (K δ : ℝ) :
    IsOpen (mixedSmallClocks S T K δ) := by
  let U₀ : Set (ℂ × ℂ) := {p | p.1 ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage continuous_fst
  have h_log_cont : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖) U₀ :=
    ContinuousOn.log (continuous_fst.norm.continuousOn) (fun p hp => norm_ne_zero_iff.mpr hp)
  let S₁ : Set (ℂ × ℂ) := {p | T < p.1.re}
  let S₂ : Set (ℂ × ℂ) := {p | T < p.2.re}
  let S₃ : Set (ℂ × ℂ) := {p | K * (Real.log ‖p.1‖ + 1) < p.1.re}
  let S₄ : Set (ℂ × ℂ) := {p | -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re}
  let S₅ : Set (ℂ × ℂ) := {p | K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ < ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}
  let S₆ : Set (ℂ × ℂ) := {p | ‖p.2‖ < δ * mixedSmallSlope S * ‖p.1‖}
  let S₇ : Set (ℂ × ℂ) := {p | p.2.re < δ * mixedSmallSlope S * p.1.re}
  have h_eq : mixedSmallClocks S T K δ =
      (U₀ ∩ S₃) ∩ (U₀ ∩ S₅) ∩ (S₁ ∩ S₂ ∩ S₄ ∩ S₆ ∩ S₇) := by
    ext p
    simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_inter_iff]
    dsimp [U₀, S₁, S₂, S₃, S₄, S₅, S₆, S₇]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
      have hp1 : p.1 ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at h1
        linarith
      exact ⟨⟨⟨hp1, h3⟩, ⟨hp1, h5⟩⟩, ⟨⟨⟨⟨h1, h2⟩, h4⟩, h6⟩, h7⟩⟩
    · rintro ⟨⟨⟨_, h3⟩, ⟨_, h5⟩⟩, ⟨⟨⟨⟨h1, h2⟩, h4⟩, h6⟩, h7⟩⟩
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
  rw [h_eq]
  have hU3 : IsOpen (U₀ ∩ S₃) := by
    have hc : ContinuousOn (fun p : ℂ × ℂ => p.1.re - K * (Real.log ‖p.1‖ + 1)) U₀ :=
      (Complex.continuous_re.comp continuous_fst).continuousOn.sub
        (continuousOn_const.mul (h_log_cont.add continuousOn_const))
    have heq3 : U₀ ∩ S₃ = U₀ ∩ (fun p : ℂ × ℂ => p.1.re - K * (Real.log ‖p.1‖ + 1)) ⁻¹' Set.Ioi 0 := by
      ext p; simp [S₃, sub_pos]
    rw [heq3]
    exact hc.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hU5 : IsOpen (U₀ ∩ S₅) := by
    have hc : ContinuousOn (fun p : ℂ × ℂ =>
        (‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) - K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) U₀ :=
      ((continuous_fst.norm.mul (Complex.continuous_re.comp continuous_snd)).add
        (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))).continuousOn.sub
        ((continuousOn_const.mul (h_log_cont.add continuousOn_const)).mul continuous_snd.norm.continuousOn)
    have heq5 : U₀ ∩ S₅ = U₀ ∩ (fun p : ℂ × ℂ =>
        (‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) - K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) ⁻¹' Set.Ioi 0 := by
      ext p; simp [S₅, sub_pos]
    rw [heq5]
    exact hc.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hS1 : IsOpen S₁ := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hS2 : IsOpen S₂ := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hS4 : IsOpen S₄ := isOpen_lt
    (continuous_const.mul (continuous_fst.norm.add continuous_snd.norm))
    (Complex.continuous_re.comp (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)))
  have hS6 : IsOpen S₆ := isOpen_lt continuous_snd.norm
    (continuous_const.mul continuous_fst.norm)
  have hS7 : IsOpen S₇ := isOpen_lt (Complex.continuous_re.comp continuous_snd)
    (continuous_const.mul (Complex.continuous_re.comp continuous_fst))
  exact (hU3.inter hU5).inter ((((hS1.inter hS2).inter hS4).inter hS6).inter hS7)

theorem smallCentralReal_isOpen_outerBox {S : MixedSpec} (G : MixedTreeCoefficients S) :
    IsOpen (mixedSmallOuterBox G) := by
  unfold mixedSmallOuterBox mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < 2 * G.amplitude} :=
    isOpen_lt continuous_fst.norm continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < 2 * G.amplitude} :=
    isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius} :=
    isOpen_lt (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
      continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * G.parameterRadius} :=
    isOpen_lt (((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem smallCentralReal_clocks_mono (S : MixedSpec) {T K : ℝ}
    (hK : 1 ≤ K) (hT : 64 * K + 68 ≤ T) {p : ℂ × ℂ}
    (hp : p ∈ mixedSmallClocks S T K 1) :
    p ∈ mixedSmallClocks S (T / 2) (K / 2) 17 := by
  rcases p with ⟨L, W⟩
  simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_ofPred_eq] at hp ⊢
  rcases hp with ⟨⟨hLre, hWre, hlogL, hconj, hdamp⟩, hWnorm, hWre_slope⟩
  have hTpos : 0 < T := by linarith
  have hKpos : 0 < K := by linarith
  have hLnorm_ge : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hLnorm_one : 1 ≤ ‖L‖ := by linarith
  have hlog_nonneg : 0 ≤ Real.log ‖L‖ + 1 := by
    linarith [Real.log_nonneg hLnorm_one]
  have hsum_nonneg : 0 ≤ ‖L‖ + ‖W‖ := by positivity
  have hW_nonneg : 0 ≤ ‖W‖ := norm_nonneg W
  have hσ_nonneg : 0 ≤ mixedSmallSlope S := by
    unfold mixedSmallSlope
    positivity
  have hKhalf : (K / 2) * (Real.log ‖L‖ + 1) ≤ K * (Real.log ‖L‖ + 1) := by
    nlinarith
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, ?_⟩, ?_, ?_⟩
  · have h1 : (K / 2) * (Real.log ‖L‖ + 1) * ‖W‖ ≤ K * (Real.log ‖L‖ + 1) * ‖W‖ :=
      mul_le_mul_of_nonneg_right hKhalf hW_nonneg
    linarith
  · have h1 : 1 * mixedSmallSlope S * ‖L‖ ≤ 17 * mixedSmallSlope S * ‖L‖ := by
      nlinarith [norm_nonneg L]
    linarith
  · have h1 : 1 * mixedSmallSlope S * L.re ≤ 17 * mixedSmallSlope S * L.re := by
      nlinarith
    linarith

end Hilbert16.MixedLayers

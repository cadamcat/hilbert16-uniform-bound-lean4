import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotFactor
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.Retest.PrefixSupport
/-!
# The slope of the real lattice sweeps
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On a real point after the common start, the speed of a later band is at most the speed of an earlier one. -/
private theorem fastPole_rate_le_of_le {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    {u : ℝ} (hu : T.geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    T.path.rate l u ≤ T.path.rate j u := by
  have hst : (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact hu
  rcases hjl.lt_or_eq with hlt | heq
  · exact (T.geometry.real_rate_order sign j j l u hst hlt).le
  · subst heq
    exact le_rfl

/-- The speed of every band on a real point after the common start is at least the exponential of the point. -/
private theorem fastPole_exp_le_rate {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    Real.exp u ≤ T.path.rate j u := by
  have hpu : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hsm : T.path.rate T.path.smallestNode u = Real.exp u := by
    unfold FreePath.rate
    have h : Filter.EventuallyEq (nhds u) (T.path.referenceLog T.path.smallestNode) Real.exp :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpu) (fun v hv => T.path.smallest_log v hv)
    rw [h.deriv_eq, Real.deriv_exp]
  have hjs : j ≤ T.path.smallestNode := by
    rw [Fin.le_def]
    have := T.path.smallest_last
    omega
  have hst : (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact hu
  rcases hjs.lt_or_eq with hlt | heq
  · rw [← hsm]
    exact (T.geometry.real_rate_order sign j j T.path.smallestNode u hst hlt).le
  · rw [heq, hsm]

/-- The retained speed on a real point after the common start is at least one, once the smallest logarithm is. -/
private theorem fastPole_one_le_rate {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.geometry.commonStart < u) (hlog : 1 ≤ T.path.referenceLog T.path.smallestNode u) :
    1 ≤ T.path.rate j u := by
  have hpu : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hexp : Real.exp u = T.path.referenceLog T.path.smallestNode u := (T.path.smallest_log u hpu).symm
  have h1 : 1 ≤ Real.exp u := by
    rw [hexp]
    exact hlog
  exact h1.trans (fastPole_exp_le_rate T sign j hu)

/-- A triangular scale system with its free values and dependent equations has the given solution. -/
private theorem fastPole_flagScaleVector_eq (F : FlagSignature m k)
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
            intro j _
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

/-- On a real point after the start of the path, with the chart backgrounds equal to the reference backgrounds,
the complex flag scales at the test input are the exponentials of the reference logarithms. -/
private theorem fastPole_flagScales_real {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (E : FlagChartExtension D) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, E.background (T.ordinary.value (v : ℂ)) l = (T.path.referenceBackground v l : ℂ)) :
    flagScales E (T.input (v : ℂ)) = fun l => (Real.exp (T.path.referenceLog l v) : ℂ) := by
  classical
  have hord : complexOrdinaryPart (T.input (v : ℂ)) = T.ordinary.value (v : ℂ) := by
    funext j
    simp [complexOrdinaryPart, PacketTest.input]
  have hfree : complexFreePart (T.input (v : ℂ)) = fun l => Complex.exp (T.path.freeLog v l) := by
    funext l
    simp [complexFreePart, PacketTest.input]
  have hfreeLog : ∀ l, T.path.freeLog v l = ((T.path.freeLog v l).re : ℂ) := fun l =>
    Complex.ext (by simp) (by simp [T.path.freeLog_real v hstart l])
  unfold flagScales
  rw [hord, hfree]
  rw [show (fun l => Complex.exp (T.path.freeLog v l)) = fun l => Complex.exp (T.path.freeLog v l) from rfl]
  apply fastPole_flagScaleVector_eq F _ _ _
  · intro l
    show (Real.exp (T.path.referenceLog (F.freeNode l) v) : ℂ) = Complex.exp (T.path.freeLog v l)
    rw [T.path.free_agreement l v hstart]
    conv_rhs => rw [hfreeLog l]
    rw [Complex.ofReal_exp]
  · intro i hi
    have hdep := T.path.dependent_agreement i v hstart hi
    show (Real.exp (T.path.referenceLog i v) : ℂ) = Complex.exp (∑ j, (F.coefficient i j : ℂ) *
      (Real.exp (T.path.referenceLog j v) : ℂ) + E.background (T.ordinary.value (v : ℂ)) i)
    rw [hbg i, hdep, Complex.ofReal_exp]
    push_cast
    rfl

/-- A small argument is not extracted at band `j` when all its coordinates before `j` vanish. -/
private theorem fastPole_flagFirstIndex_ge {ν : Space m} {j : ℕ} (hj : j ≤ m)
    (hν : ∀ l : Fin m, l.val < j → ν l = 0) : j ≤ flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · by_contra hlt
    push_neg at hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec h
    exact hne (hν ⟨Nat.find h, hl⟩ hlt)
  · exact hj

/-- On a real point after the start of the path, the retained ratio at the band point is the exponential of the ratio
node's reference logarithm times the unit and the two correction factors. Copy of `fastPoleRatio_value_pointAt`
with the inverse scale computed from the real-column identity. Source: `08-mixed.tex:120–126,1170–1175`. -/
private theorem fastPole_value_real {A : PrimitiveFlagMap (.mixed S C) D} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.ratioNode.val) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, (fastExtension D).background (T.ordinary.value (v : ℂ)) l =
      (T.path.referenceBackground v l : ℂ))
    (hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ)))) :
    (fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))) =
      (Real.exp (T.path.referenceLog g.ratioNode v) : ℂ) *
        (g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input (v : ℂ))) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
              (complexOrdinaryPart (T.input (v : ℂ))) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
              (complexOrdinaryPart (T.input (v : ℂ))) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)) := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let x : ComplexSpace (n + k) := T.input (v : ℂ)
  have hF1 : flagScales (fastExtension D) x = fun l => (Real.exp (T.path.referenceLog l v) : ℂ) :=
    fastPole_flagScales_real T (fastExtension D) hstart hbg
  have hZ' : flagScales (fastExtension D) x g.ratioNode =
      (Real.exp (T.path.referenceLog g.ratioNode v) : ℂ) := congrFun hF1 _
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinvslot : Q.inverseSlot = fastSlotEquiv g inv := rfl
  have hrow : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S) ν
      ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    have hslotid : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
      rw [hinvslot]
      exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inv)
    rw [hslotid]
    rfl
  have hfirst : j ≤ flagFirstIndex (P.exponent Q.inverseSlot) := by
    rw [hrow]
    apply fastPole_flagFirstIndex_ge (by have := g.ratioNode.isLt; omega)
    intro l hl
    exact F.triangular g.ratioNode l (by
      rw [Fin.le_def]
      omega)
  have hnot : ¬ P.Early j Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge hfirst
  have hslot : ((P.pointAt j x).1) Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [FlagPresentation.pointAt, hnot]
  have hslotid : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
    rw [hinvslot]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inv)
  have hfac : ∀ w, P.factor Q.inverseSlot w = Complex.exp (-(fastExtension D).background w g.ratioNode) := by
    intro w
    show fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm Q.inverseSlot).1 w = _
    rw [hslotid]
    rfl
  have hord : complexOrdinaryPart x = T.ordinary.value (v : ℂ) := by
    funext i
    simp [x, complexOrdinaryPart, PacketTest.input]
  have hdepk : (Real.exp (T.path.referenceLog g.ratioNode v) : ℂ) =
      Complex.exp (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l +
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) := by
    have hdep := T.path.dependent_agreement g.ratioNode v hstart g.ratio_dependent
    rw [hord, hbg g.ratioNode]
    simp only [hF1]
    rw [hdep, Complex.ofReal_exp]
    push_cast
    rfl
  have harg_arg : P.argument Q.inverseSlot x =
      Complex.exp (-(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l)) *
        Complex.exp (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) := by
    unfold FlagPresentation.argument
    rw [hrow, hfac]
    unfold flagShiftFrom
    simp
  have hmul : P.argument Q.inverseSlot x * flagScales (fastExtension D) x g.ratioNode = 1 := by
    rw [harg_arg, hZ', hdepk, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hZne : flagScales (fastExtension D) x g.ratioNode ≠ 0 := by
    rw [hZ']
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have harg : P.argument Q.inverseSlot x = (flagScales (fastExtension D) x g.ratioNode)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  have hden : 1 + ∑ t, Q.denominator t (complexOrdinaryPart x) * (P.pointAt j x).1 t ≠ 0 := hreg.2
  have hunit : (fastPoleRatio g (fastExtension D)).unit = g.ratioUnit (fastExtension D) := rfl
  have hpt : ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).2 =
      complexOrdinaryPart (T.input (v : ℂ)) := rfl
  rw [← hZ']
  unfold RationalPoleRatio.value
  rw [hslot, harg]
  simp only [hunit, hpt]
  field_simp [hZne, hden]

/-- A real exponential sum is at least half its leading term when the leading coefficient is positive, the lower
coefficients vanish, the higher coefficients are bounded, and their logarithms lie a large gap below the leading one. -/
private theorem fastPole_sum_lower {N : ℕ} (ν L : Fin N → ℝ) (f : Fin N) (A c : ℝ)
    (hlow : ∀ l, l < f → ν l = 0) (hA : 0 ≤ A) (hbound : ∀ l, f < l → |ν l| ≤ A)
    (hgap : ∀ l, f < l → L l + c ≤ L f) (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2) :
    ν f / 2 * Real.exp (L f) ≤ ∑ l, ν l * Real.exp (L l) := by
  set X : ℝ := ν f * Real.exp (L f) with hX
  set Y : ℝ := A * Real.exp (L f) * Real.exp (-c) with hY
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
  have hterm : ∀ l, (if l = f then X else 0) - Y ≤ ν l * Real.exp (L l) := by
    intro l
    rcases lt_trichotomy l f with hlt | heq | hgt
    · rw [if_neg (ne_of_lt hlt), hlow l hlt, zero_mul]
      linarith
    · rw [heq, if_pos rfl]
      linarith
    · rw [if_neg (ne_of_gt hgt)]
      have hexp : Real.exp (L l) ≤ Real.exp (L f) * Real.exp (-c) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hgap l hgt])
      have h1 : -|ν l| * Real.exp (L l) ≤ ν l * Real.exp (L l) :=
        mul_le_mul_of_nonneg_right (neg_abs_le (ν l)) (Real.exp_pos _).le
      have h2 : |ν l| * Real.exp (L l) ≤ A * Real.exp (L l) :=
        mul_le_mul_of_nonneg_right (hbound l hgt) (Real.exp_pos _).le
      have h3 : A * Real.exp (L l) ≤ Y := by
        rw [hY, mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp hA
      linarith
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hNY : (N : ℝ) * Y ≤ X / 2 := by
    have : (N : ℝ) * Y = ((N : ℝ) * A * Real.exp (-c)) * Real.exp (L f) := by
      rw [hY]
      ring
    rw [this, hX]
    have hE : 0 ≤ Real.exp (L f) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hsmall hE]
  have hhalf : ν f / 2 * Real.exp (L f) = X / 2 := by
    rw [hX]
    ring
  linarith

/-- The ordinary clock values are Lipschitz on the doubled closed chart ball. Copy of the clock estimate of the
ratio-motion lemmas. -/
private theorem fastPole_clock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (c : Fin 2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖ := by
  let Y := fastChartData A
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ (Y.clock c).domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
    fin_cases c
    · exact h.1.1.2
    · exact h.1.2
  have hloc : LocallyLipschitzOn s (fun w => (Y.clock c).value w) := by
    intro w hw
    obtain ⟨K₀, t, ht, hK⟩ := ((Y.clock c).analytic w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K₀, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K₀, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K₀ : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖(Y.clock c).value w - (Y.clock c).value w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Derivative of a composition with a curve, bounded by a Lipschitz constant of the outer function on a
neighbourhood of the curve point: `‖(f ∘ p)'(u)‖ ≤ L (‖p'(u)‖ + 1)`. -/
private theorem fastPole_deriv_comp {n : ℕ} (f : ComplexSpace n → ℂ) (p : ℝ → ComplexSpace n)
    (p' : ComplexSpace n) (u L : ℝ) (hL : 0 ≤ L) (hf : DifferentiableAt ℂ f (p u)) (hp : HasDerivAt p p' u)
    (hlip : ∀ᶠ v in nhds u, ‖f (p v) - f (p u)‖ ≤ L * ‖p v - p u‖) :
    ∃ D : ℂ, HasDerivAt (fun v => f (p v)) D u ∧ ‖D‖ ≤ L * (‖p'‖ + 1) := by
  have hfR : HasFDerivAt f ((fderiv ℂ f (p u)).restrictScalars ℝ) (p u) :=
    hf.hasFDerivAt.restrictScalars ℝ
  have hcomp := hfR.comp_hasDerivAt u hp
  refine ⟨_, hcomp, ?_⟩
  apply hcomp.le_of_lip' (by positivity)
  have hsmall := (hasDerivAt_iff_isLittleO.mp hp).def one_pos
  filter_upwards [hlip, hsmall] with v hv1 hv2
  have hpv : ‖p v - p u‖ ≤ (‖p'‖ + 1) * ‖v - u‖ := by
    have hsm : ‖(v - u) • p'‖ = ‖v - u‖ * ‖p'‖ := norm_smul _ _
    have h1 : ‖p v - p u‖ ≤ ‖p v - p u - (v - u) • p'‖ + ‖(v - u) • p'‖ := by
      have := norm_add_le (p v - p u - (v - u) • p') ((v - u) • p')
      rwa [sub_add_cancel] at this
    have h2 : ‖p v - p u - (v - u) • p'‖ ≤ 1 * ‖v - u‖ := by simpa using hv2
    nlinarith [norm_nonneg (v - u), norm_nonneg p']
  show ‖f (p v) - f (p u)‖ ≤ L * (‖p'‖ + 1) * ‖v - u‖
  calc ‖f (p v) - f (p u)‖ ≤ L * ‖p v - p u‖ := hv1
    _ ≤ L * ((‖p'‖ + 1) * ‖v - u‖) := mul_le_mul_of_nonneg_left hpv hL
    _ = L * (‖p'‖ + 1) * ‖v - u‖ := by ring

/-- On a real point after the start of the path, a shift monomial times a factor of norm at most `K` has norm at most
`K exp(-(ν_f/2) Z_f)`, where `f` is the leading coordinate of the exponent. -/
private theorem fastPole_shift_norm_le {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (E : FlagChartExtension D) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, E.background (T.ordinary.value (v : ℂ)) l = (T.path.referenceBackground v l : ℂ))
    (ν : Space m) (K : ℝ) (hK : 0 ≤ K) (φ : ℂ) (hφ : ‖φ‖ ≤ K) (f : Fin m) (hf : 0 < ν f)
    (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ) (hA : 0 ≤ A) (hbound : ∀ l, f < l → |ν l| ≤ A)
    (hgap : ∀ l, f < l → T.path.referenceLog l v + c ≤ T.path.referenceLog f v)
    (hsmall : (m : ℝ) * A * Real.exp (-c) ≤ ν f / 2) :
    ‖flagShiftFrom E 0 ν (T.input (v : ℂ)) * φ‖ ≤
      K * Real.exp (-(ν f / 2 * Real.exp (T.path.referenceLog f v))) := by
  have hflag := fastPole_flagScales_real T E hstart hbg
  have hS := fastPole_sum_lower ν (fun l => T.path.referenceLog l v) f A c hlow hA hbound hgap hsmall
  have hre : (-∑ l : Fin m, if 0 ≤ l.val then (ν l : ℂ) * flagScales E (T.input (v : ℂ)) l else 0).re =
      -∑ l, ν l * Real.exp (T.path.referenceLog l v) := by
    simp only [hflag, Nat.zero_le, if_true, Complex.neg_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
  have hnorm : ‖flagShiftFrom E 0 ν (T.input (v : ℂ))‖ =
      Real.exp (-∑ l, ν l * Real.exp (T.path.referenceLog l v)) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hre]
  rw [norm_mul, hnorm]
  have hexp : Real.exp (-∑ l, ν l * Real.exp (T.path.referenceLog l v)) ≤
      Real.exp (-(ν f / 2 * Real.exp (T.path.referenceLog f v))) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [mul_comm K]
  exact mul_le_mul hexp hφ (norm_nonneg _) (Real.exp_pos _).le

/-- Derivative of a shift monomial times a differentiable factor: `(exp(-S) φ)' = exp(-S)(φ' - φ S')` where
`S = ∑ ν_l exp(L_l)` and `S' = ∑ ν_l exp(L_l) Λ_l`, with `Λ_l` the derivative of `L_l` at the point. -/
private theorem fastPole_hasDerivAt_shift_mul {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ) (Λ : Fin N → ℝ)
    (u : ℝ) (hL : ∀ l, HasDerivAt (L l) (Λ l) u)
    (φ : ℝ → ℂ) (φ' : ℂ) (hφ : HasDerivAt φ φ' u) :
    HasDerivAt (fun v => Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ)) * φ v)
      (Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ)))) u := by
  have hE : ∀ l, HasDerivAt (fun v => (ν l : ℂ) * (Real.exp (L l v) : ℂ))
      ((ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) u := by
    intro l
    have h1 : HasDerivAt (fun v => Real.exp (L l v)) (Real.exp (L l u) * Λ l) u := (hL l).exp
    have h2 : HasDerivAt (fun v => ((Real.exp (L l v) : ℝ) : ℂ))
        (((Real.exp (L l u) * Λ l : ℝ)) : ℂ) u := h1.ofReal_comp
    convert h2.const_mul (ν l : ℂ) using 1
    push_cast
    ring
  have hS : HasDerivAt (fun v => -∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ))
      (-∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) u := by
    have hsum := (HasDerivAt.sum (fun l (_ : l ∈ Finset.univ) => hE l)).neg
    convert hsum using 1
    funext v
    simp [Finset.sum_apply]
  have hexp := hS.cexp
  have hprod := hexp.mul hφ
  convert hprod using 1
  ring

/-- The ordinary point of the test input along the real line is differentiable, with derivative of norm at most the
small-jet bound at that point. -/
private theorem fastPole_ordinary_hasDerivAt {W : PacketRequest m n k b} (T : PacketTest F n b W) {u : ℝ}
    (hu : (u : ℂ) ∈ T.ordinary.domain) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ ε) :
    ∃ p' : ComplexSpace n,
      HasDerivAt (fun v : ℝ => complexOrdinaryPart (T.input (v : ℂ))) p' u ∧ ‖p'‖ ≤ ε := by
  have hcomp : ∀ z : ℂ, complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    intro z
    funext i
    simp [complexOrdinaryPart, PacketTest.input]
  simp only [hcomp]
  have hd : DifferentiableAt ℂ T.ordinary.value (u : ℂ) :=
    (T.ordinary.holomorphic (u : ℂ) hu).differentiableAt
  have hder0 : HasDerivAt (fun v : ℝ => T.ordinary.value (v : ℂ)) (deriv T.ordinary.value (u : ℂ)) u :=
    hasDerivAt_pi.mpr fun i => HasDerivAt.comp_ofReal ((hasDerivAt_pi.mp hd.hasDerivAt) i)
  refine ⟨deriv T.ordinary.value (u : ℂ), hder0, ?_⟩
  apply (pi_norm_le_iff_of_nonneg hε0).mpr
  intro i
  have hi : HasDerivAt (fun v : ℝ => T.ordinary.value (v : ℂ) i) (deriv T.ordinary.value (u : ℂ) i) u :=
    (hasDerivAt_pi.mp hder0) i
  have hopen : ∀ᶠ v : ℝ in nhds u, (v : ℂ) ∈ T.ordinary.domain :=
    (T.ordinary.domain_open.preimage Complex.continuous_ofReal).mem_nhds hu
  have hev : (fun v : ℝ => T.ordinary.value (v : ℂ) i) =ᶠ[nhds u]
      (fun v : ℝ => (T.ordinary.real_reference v i : ℂ)) := by
    filter_upwards [hopen] with v hv
    rw [T.ordinary.real_agreement v hv]
  have hder := hi.congr_of_eventuallyEq hev.symm
  have hreal : deriv (fun v : ℝ => (T.ordinary.real_reference v i : ℂ)) u =
      deriv T.ordinary.value (u : ℂ) i := hder.deriv
  have hb := hε i
  unfold realJet at hb
  simp only [Function.iterate_one] at hb
  rw [← hreal]
  exact hb

/-- A chart background evaluated at the ordinary point of the test input has the derivative of the reference background
near a real point after the start. -/
private theorem fastPole_bg_hasDerivAt {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (E : FlagChartExtension D) {u : ℝ}
    (hcolE : ∀ᶠ v : ℝ in nhds u, ∀ l, E.background (T.ordinary.value (v : ℂ)) l =
      (T.path.referenceBackground v l : ℂ)) (l : Fin m) :
    HasDerivAt (fun v : ℝ => E.background (T.ordinary.value (v : ℂ)) l)
      ((deriv (fun w : ℝ => T.path.referenceBackground w l) u : ℝ) : ℂ) u := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => T.path.referenceBackground w l) :=
    (contDiff_apply ℝ ℝ l).comp T.path.referenceBackground_smooth
  have hd : HasDerivAt (fun w : ℝ => T.path.referenceBackground w l)
      (deriv (fun w : ℝ => T.path.referenceBackground w l) u) u :=
    (hsm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hR := hd.ofReal_comp
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [hcolE] with v hv
  exact hv l

/-- The theta-node factor `exp(background_l - background_lead)` along the real line: its derivative is bounded by
twice the background derivative bound times the factor, which is bounded by the background bound. -/
private theorem fastPole_theta_node_deriv {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (E : FlagChartExtension D) {u : ℝ} (lead l : Fin m) (B M : ℝ)
    (hcolE : ∀ᶠ v : ℝ in nhds u, ∀ i, E.background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, E.background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M) :
    HasDerivAt (fun v : ℝ => Complex.exp (E.background (T.ordinary.value (v : ℂ)) l -
        E.background (T.ordinary.value (v : ℂ)) lead))
      (Complex.exp (E.background (T.ordinary.value (u : ℂ)) l - E.background (T.ordinary.value (u : ℂ)) lead) *
        (((deriv (fun w : ℝ => T.path.referenceBackground w l) u : ℝ) : ℂ) -
          ((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ))) u ∧
      ‖Complex.exp (E.background (T.ordinary.value (u : ℂ)) l - E.background (T.ordinary.value (u : ℂ)) lead)‖ ≤
        Real.exp (2 * B) ∧
      ‖Complex.exp (E.background (T.ordinary.value (u : ℂ)) l - E.background (T.ordinary.value (u : ℂ)) lead) *
        (((deriv (fun w : ℝ => T.path.referenceBackground w l) u : ℝ) : ℂ) -
          ((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ))‖ ≤
        Real.exp (2 * B) * (2 * M) := by
  have hbgd := fastPole_bg_hasDerivAt T E hcolE l
  have hbgl := fastPole_bg_hasDerivAt T E hcolE lead
  have hψ := hbgd.sub hbgl
  have hφ := hψ.cexp
  refine ⟨hφ, ?_, ?_⟩
  · have hl : ‖E.background (T.ordinary.value (u : ℂ)) l‖ ≤ B := by
      rw [hcol0 l, Complex.norm_real, Real.norm_eq_abs]
      exact hB l
    have hle : ‖E.background (T.ordinary.value (u : ℂ)) lead‖ ≤ B := by
      rw [hcol0 lead, Complex.norm_real, Real.norm_eq_abs]
      exact hB lead
    have hψn := norm_sub_le (E.background (T.ordinary.value (u : ℂ)) l)
      (E.background (T.ordinary.value (u : ℂ)) lead)
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by linarith))
  · have hD : ‖((deriv (fun w : ℝ => T.path.referenceBackground w l) u : ℝ) : ℂ) -
        ((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ)‖ ≤ 2 * M := by
      have hn := norm_sub_le ((deriv (fun w : ℝ => T.path.referenceBackground w l) u : ℝ) : ℂ)
        ((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      linarith [hM l, hM lead]
    have hl : ‖E.background (T.ordinary.value (u : ℂ)) l‖ ≤ B := by
      rw [hcol0 l, Complex.norm_real, Real.norm_eq_abs]
      exact hB l
    have hle : ‖E.background (T.ordinary.value (u : ℂ)) lead‖ ≤ B := by
      rw [hcol0 lead, Complex.norm_real, Real.norm_eq_abs]
      exact hB lead
    have hψn := norm_sub_le (E.background (T.ordinary.value (u : ℂ)) l)
      (E.background (T.ordinary.value (u : ℂ)) lead)
    have hexpb : ‖Complex.exp (E.background (T.ordinary.value (u : ℂ)) l -
        E.background (T.ordinary.value (u : ℂ)) lead)‖ ≤ Real.exp (2 * B) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by linarith))
    rw [norm_mul]
    exact mul_le_mul hexpb hD (norm_nonneg _) (Real.exp_pos _).le

/-- The ordinary part of the test input is the ordinary value of the test. -/
private theorem fastPole_ordPart_input {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext i
  simp [complexOrdinaryPart, PacketTest.input]

/-- The theta-ordinary factor `clock_c(p) exp(-background_lead(p))` along the real line: its derivative has norm at most
`(|M| + 1) L exp B + K₁ M`, where `L` is a Lipschitz constant of the clock on the doubled chart ball, `B` bounds the lead
background and `M` a bound on both the ordinary velocity and the derivative of the lead background. -/
private theorem fastPole_theta_ord_deriv {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) (c : Fin 2)
    {W : PacketRequest m n k b} (T : PacketTest F n b W) {u : ℝ} (lead : Fin m) (L B K₁ M : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖)
    (hu : (u : ℂ) ∈ T.ordinary.domain)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hε1 : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ |M|)
    (hcolE : ∀ᶠ v : ℝ in nhds u, ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hB : |T.path.referenceBackground u lead| ≤ B)
    (hM : |deriv (fun w : ℝ => T.path.referenceBackground w lead) u| ≤ M)
    (hK₁ : ‖((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
      Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead)‖ ≤ K₁)
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i =
      (T.path.referenceBackground u i : ℂ)) :
    ∃ Dv : ℂ, HasDerivAt (fun v : ℝ => ((fastChartData A).clock c).value (T.ordinary.value (v : ℂ)) *
        Complex.exp (-(fastExtension D).background (T.ordinary.value (v : ℂ)) lead)) Dv u ∧
      ‖Dv‖ ≤ (|M| + 1) * L * Real.exp B + K₁ * M := by
  have hp0 := fastPole_ordinary_hasDerivAt T hu |M| (abs_nonneg _) hε1
  obtain ⟨p', hp, hp'⟩ := hp0
  have hpfun : (fun v : ℝ => complexOrdinaryPart (T.input (v : ℂ))) =
      fun v : ℝ => T.ordinary.value (v : ℂ) := by
    funext v
    exact fastPole_ordPart_input T _
  rw [hpfun] at hp
  have hsub : Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) ⊆ ((fastChartData A).clock c).domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
    fin_cases c
    · exact h.1.1.2
    · exact h.1.2
  have hballsub : Metric.ball (fun i => (b i : ℂ)) κ.radius ⊆ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos]))
  have hdiff : DifferentiableAt ℂ (fun w => ((fastChartData A).clock c).value w) (T.ordinary.value (u : ℂ)) :=
    (((fastChartData A).clock c).analytic _ (hsub (hballsub hpu))).differentiableAt
  have hcont : ContinuousAt (fun v : ℝ => T.ordinary.value (v : ℂ)) u := hp.continuousAt
  have hev : ∀ᶠ v : ℝ in nhds u, T.ordinary.value (v : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    hcont.eventually_mem (Metric.isOpen_ball.mem_nhds hpu)
  have hlip : ∀ᶠ v : ℝ in nhds u, ‖((fastChartData A).clock c).value (T.ordinary.value (v : ℂ)) -
      ((fastChartData A).clock c).value (T.ordinary.value (u : ℂ))‖ ≤
        L * ‖T.ordinary.value (v : ℂ) - T.ordinary.value (u : ℂ)‖ := by
    filter_upwards [hev] with v hv
    exact hL _ (hballsub hv) _ (hballsub hpu)
  obtain ⟨D1, hD1, hD1b⟩ := fastPole_deriv_comp (fun w => ((fastChartData A).clock c).value w)
    (fun v : ℝ => T.ordinary.value (v : ℂ)) p' u L hL0 hdiff hp hlip
  have hbgl := (fastPole_bg_hasDerivAt T (fastExtension D) hcolE lead).neg
  have he := hbgl.cexp
  have hprod := hD1.mul he
  refine ⟨_, hprod, ?_⟩
  have hpn : ‖p'‖ ≤ |M| := hp'
  have hD1' : ‖D1‖ ≤ (|M| + 1) * L := by
    have h2 : L * (‖p'‖ + 1) ≤ L * (|M| + 1) := mul_le_mul_of_nonneg_left (by linarith) hL0
    linarith
  have hBu : ‖(fastExtension D).background (T.ordinary.value (u : ℂ)) lead‖ ≤ B := by
    rw [hcol0 lead, Complex.norm_real, Real.norm_eq_abs]
    exact hB
  have he_norm : ‖Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead)‖ ≤
      Real.exp B := by
    rw [Complex.norm_exp, Complex.neg_re]
    apply Real.exp_le_exp.mpr
    linarith [neg_le_abs ((fastExtension D).background (T.ordinary.value (u : ℂ)) lead).re,
      Complex.abs_re_le_norm ((fastExtension D).background (T.ordinary.value (u : ℂ)) lead)]
  have hb1 : ‖D1 * Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead)‖ ≤
      (|M| + 1) * L * Real.exp B := by
    rw [norm_mul]
    exact mul_le_mul hD1' he_norm (norm_nonneg _) (by positivity)
  have hb2 : ‖((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
      (Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead) *
        -((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ))‖ ≤ K₁ * M := by
    have hrw : ((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
        (Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead) *
          -((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ)) =
        -((((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
          Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead)) *
          ((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ)) := by ring
    rw [hrw, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hK₁ hM (abs_nonneg _) ((norm_nonneg _).trans hK₁)
  calc ‖D1 * Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead) +
        ((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
          (Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead) *
            -((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ))‖
      ≤ ‖D1 * Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead)‖ +
        ‖((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
          (Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) lead) *
            -((deriv (fun w : ℝ => T.path.referenceBackground w lead) u : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ (|M| + 1) * L * Real.exp B + K₁ * M := add_le_add hb1 hb2

/-- A lexicographically negative leading coordinate gives a negative exponent. Copy of the exponent lemma of the
small-argument module. -/
private theorem fastPole_exp_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem fastPole_firstIndex_eq {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem fastPole_firstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [fastPole_firstIndex_eq h]
  exact (Nat.find_spec h).1

private theorem fastPole_firstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact fastPole_firstIndex_eq h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem fastPole_firstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [fastPole_firstIndex_eq hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem fastPole_firstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact fastPole_firstIndex_lt_of_exists hex

private theorem fastPole_firstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := fastPole_firstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact fastPole_firstIndex_zero_of_lt l.isLt hl
    have := fastPole_exp_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- A non-extracted small argument of the base presentation, near a real point after the start of the path, is the
shift monomial of its exponent times its factor at the ordinary point. -/
private theorem fastPole_pointAt_eventually {A : PrimitiveFlagMap (.mixed S C) D} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t) {u : ℝ}
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ l, (fastExtension D).background (T.ordinary.value (v : ℂ)) l =
      (T.path.referenceBackground v l : ℂ)) :
    ∀ᶠ v : ℝ in nhds u,
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t =
        Complex.exp (-∑ l, ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t l : ℂ) *
          (Real.exp (T.path.referenceLog l v) : ℂ)) *
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (v : ℂ)) := by
  filter_upwards [hcolE] with v hv
  obtain ⟨hs, hb⟩ := hv
  have hflag := fastPole_flagScales_real T (fastExtension D) hs hb
  have hord := fastPole_ordPart_input T (v : ℂ)
  simp only [FlagPresentation.pointAt, hnot, if_false, FlagPresentation.argument, hord]
  unfold flagShiftFrom
  simp only [hflag, Nat.zero_le, if_true]

/-- Bound of the derivative of a shift monomial times a factor, on a real point: with `S' = ∑ ν_l Z_l Λ_l` and the
decay `‖exp(-S)‖ ≤ exp(-(ν_f/2) Z_f)`, the term `exp(-S)(φ' - φ S')` has norm at most `Cφ + Kφ N A (2/ν_f) Λ_j`. -/
private theorem fastPole_shift_deriv_bound {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ) (Λ : Fin N → ℝ) (u : ℝ)
    (f j : Fin N) (hf : 0 < ν f) (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ)
    (hA : ∀ l, |ν l| ≤ A) (hgap : ∀ l, f < l → L l u + c ≤ L f u) (hc : 0 ≤ c)
    (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2)
    (hΛpos : ∀ l, 0 ≤ Λ l) (hΛle : ∀ l, f ≤ l → Λ l ≤ Λ j) (hΛj : 1 ≤ Λ j)
    (hLpos : ∀ l, 0 < Real.exp (L l u))
    (φ : ℝ → ℂ) (φ' : ℂ) (Kφ Cφ : ℝ) (hKφ : ‖φ u‖ ≤ Kφ) (hCφ : ‖φ'‖ ≤ Cφ) :
    ‖Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ)))‖ ≤
      Cφ + Kφ * (N * A * (2 / ν f)) * Λ j := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA f)
  have hZf : 0 < Real.exp (L f u) := hLpos f
  have hΛj0 : 0 ≤ Λ j := by linarith
  have hKφ0 : 0 ≤ Kφ := (norm_nonneg _).trans hKφ
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans hCφ
  have hsum := fastPole_sum_lower ν (fun l => L l u) f A c hlow hA0 (fun l _ => hA l)
    (fun l hl => hgap l hl) hsmall
  set Zf := Real.exp (L f u) with hZf_def
  set Sr := ∑ l, ν l * Real.exp (L l u) with hSr
  have hSc : (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) = ((-Sr : ℝ) : ℂ) := by
    rw [hSr]
    push_cast
    rfl
  have hx0 : 0 ≤ ν f / 2 * Zf := by positivity
  have hEdec : Real.exp (-Sr) ≤ Real.exp (-(ν f / 2 * Zf)) := Real.exp_le_exp.mpr (by linarith)
  -- bound of the derivative sum
  have hSp : ‖∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤ N * A * Zf * Λ j := by
    refine (norm_sum_le _ _).trans ?_
    have hRHS0 : 0 ≤ A * Zf * Λ j := mul_nonneg (mul_nonneg hA0 hZf.le) hΛj0
    have hterm : ∀ l : Fin N, ‖(ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤ A * Zf * Λ j := by
      intro l
      by_cases hν : ν l = 0
      · rw [hν]
        simpa using hRHS0
      · have hfl : f ≤ l := by
          by_contra hlt
          push_neg at hlt
          exact hν (hlow l hlt)
        have hZl : Real.exp (L l u) ≤ Zf := by
          by_cases hlf : l = f
          · rw [hlf]
          · have hlt' : f < l := lt_of_le_of_ne hfl (Ne.symm hlf)
            exact Real.exp_le_exp.mpr (by linarith [hgap l hlt'])
        have hΛl : Λ l ≤ Λ j := hΛle l hfl
        have h3 : Real.exp (L l u) * Λ l ≤ Zf * Λ j := mul_le_mul hZl hΛl (hΛpos l) hZf.le
        have hpos1 : 0 ≤ Real.exp (L l u) * Λ l := mul_nonneg (hLpos l).le (hΛpos l)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hLpos l), abs_of_nonneg (hΛpos l)]
        calc |ν l| * (Real.exp (L l u) * Λ l) ≤ A * (Real.exp (L l u) * Λ l) :=
              mul_le_mul_of_nonneg_right (hA l) hpos1
          _ ≤ A * (Zf * Λ j) := mul_le_mul_of_nonneg_left h3 hA0
          _ = A * Zf * Λ j := by ring
    calc ∑ l : Fin N, ‖(ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖
        ≤ ∑ _l : Fin N, A * Zf * Λ j := Finset.sum_le_sum fun l _ => hterm l
      _ = N * A * Zf * Λ j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  -- the combined bound
  have hXle : ‖φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤
      Cφ + Kφ * (N * A * Zf * Λ j) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h := mul_le_mul hKφ hSp (norm_nonneg _) hKφ0
    linarith
  have hnorm : ‖Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ))‖ = Real.exp (-Sr) := by
    rw [hSc, Complex.norm_exp, Complex.ofReal_re]
  -- the decay times the leading scale
  have hZE : Zf * Real.exp (-(ν f / 2 * Zf)) ≤ 2 / ν f := by
    set x := ν f / 2 * Zf with hxdef
    have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hxe : x * Real.exp (-x) ≤ 1 := by
      calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hZx : Zf = (2 / ν f) * x := by
      rw [hxdef]
      field_simp
    rw [hZx]
    have h2 : (0:ℝ) ≤ 2 / ν f := by positivity
    calc 2 / ν f * x * Real.exp (-x) = (2 / ν f) * (x * Real.exp (-x)) := by ring
      _ ≤ (2 / ν f) * 1 := mul_le_mul_of_nonneg_left hxe h2
      _ = 2 / ν f := by ring
  have hE1 : Real.exp (-(ν f / 2 * Zf)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [norm_mul, hnorm]
  calc Real.exp (-Sr) * ‖φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖
      ≤ Real.exp (-Sr) * (Cφ + Kφ * (N * A * Zf * Λ j)) :=
        mul_le_mul_of_nonneg_left hXle (Real.exp_pos _).le
    _ ≤ Real.exp (-(ν f / 2 * Zf)) * (Cφ + Kφ * (N * A * Zf * Λ j)) :=
        mul_le_mul_of_nonneg_right hEdec (by positivity)
    _ = Cφ * Real.exp (-(ν f / 2 * Zf)) + Kφ * N * A * Λ j *
          (Zf * Real.exp (-(ν f / 2 * Zf))) := by ring
    _ ≤ Cφ + Kφ * (N * A * (2 / ν f)) * Λ j := by
        have h1 : Cφ * Real.exp (-(ν f / 2 * Zf)) ≤ Cφ := by
          nlinarith [Real.exp_pos (-(ν f / 2 * Zf))]
        have hK : 0 ≤ Kφ * N * A * Λ j := by positivity
        have h2 : Kφ * N * A * Λ j * (Zf * Real.exp (-(ν f / 2 * Zf))) ≤
            Kφ * N * A * Λ j * (2 / ν f) := mul_le_mul_of_nonneg_left hZE hK
        have h3 : Kφ * (N * A * (2 / ν f)) * Λ j = Kφ * N * A * Λ j * (2 / ν f) := by ring
        rw [h3]
        linarith

/-- Exponential of a three-term combination of complex numbers of norm at most `B`. -/
private theorem fastPole_norm_exp_three {z1 z2 z3 : ℂ} {B : ℝ} (h1 : ‖z1‖ ≤ B) (h2 : ‖z2‖ ≤ B)
    (h3 : ‖z3‖ ≤ B) : ‖Complex.exp (z1 - z2 - z3)‖ ≤ Real.exp (3 * B) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hn1 := norm_sub_le z1 z2
  have hn2 := norm_sub_le (z1 - z2) z3
  have hre := Complex.re_le_norm (z1 - z2 - z3)
  linarith

/-- Difference of three real casts with real parts bounded by `M`. -/
private theorem fastPole_norm_three_casts {a b c : ℝ} {M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    ‖((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) - ((c : ℝ) : ℂ)‖ ≤ 3 * M := by
  have hn1 := norm_sub_le ((a : ℝ) : ℂ) ((b : ℝ) : ℂ)
  have hn2 := norm_sub_le (((a : ℝ) : ℂ) - ((b : ℝ) : ℂ)) ((c : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hn2
  rw [Complex.norm_real, Real.norm_eq_abs] at hn1
  rw [Complex.norm_real, Real.norm_eq_abs] at hn1
  linarith

/-- A small argument with the shift form `exp(-S) φ` near a real point has a derivative of norm at most
`Cφ + Kφ N A (2/ν_f) Λ_j`. -/
private theorem fastPole_term_bound {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ) (Λ : Fin N → ℝ) (u : ℝ)
    (hL : ∀ l, HasDerivAt (L l) (Λ l) u) (y φ : ℝ → ℂ) (φ' : ℂ) (hφ : HasDerivAt φ φ' u)
    (hy : ∀ᶠ v in nhds u, y v = Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ)) * φ v)
    (f j : Fin N) (hf : 0 < ν f) (hjf : j ≤ f) (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ)
    (hA : ∀ l, |ν l| ≤ A) (hgap : ∀ l, f < l → L l u + c ≤ L f u) (hc : 0 ≤ c)
    (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2)
    (hΛpos : ∀ l, 0 ≤ Λ l) (hΛle : ∀ l, f ≤ l → Λ l ≤ Λ j) (hΛj : 1 ≤ Λ j)
    (hLpos : ∀ l, 0 < Real.exp (L l u)) (Kφ Cφ : ℝ) (hKφ : ‖φ u‖ ≤ Kφ) (hCφ : ‖φ'‖ ≤ Cφ) :
    ∃ dt : ℂ, HasDerivAt y dt u ∧ ‖dt‖ ≤ Cφ + Kφ * (N * A * (2 / ν f)) * Λ j := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, HasDerivAt (fun v => Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ)) * φ v) D u :=
    ⟨_, fastPole_hasDerivAt_shift_mul ν L Λ u hL φ φ' hφ⟩
  refine ⟨D, hD.congr_of_eventuallyEq hy, ?_⟩
  have hb := fastPole_shift_deriv_bound ν L Λ u f j hf hlow A c hA hgap hc hsmall hΛpos hΛle hΛj hLpos φ φ' Kφ Cφ hKφ hCφ
  have hD' : D = Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) :=
    ((fastPole_hasDerivAt_shift_mul ν L Λ u hL φ φ' hφ).unique hD).symm
  rw [hD']
  exact hb

/-- The derivative of a theta-node small argument along the real line is at most a fixed constant times the rate of
the owner band. -/
private theorem fastPole_slot_node_deriv {A : PrimitiveFlagMap (.mixed S C) D} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t)
    (c : Fin 2) (l : Fin m)
    (hslot : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaNode c l)
    {u : ℝ} (f : Fin m)
    (hf : (f : ℕ) = flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t))
    (μ A' c' B M : ℝ) (hμ : 0 < μ)
    (hμf : μ ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)
    (hA' : ∀ x, |(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x| ≤ A')
    (hc' : 0 ≤ c')
    (hgap : ∀ x : Fin m, f < x → T.path.referenceLog x u + c' ≤ T.path.referenceLog f u)
    (hsmall : (m : ℝ) * A' * Real.exp (-c') ≤ μ / 2)
    (hΛle : ∀ x : Fin m, f ≤ x → T.path.rate x u ≤ T.path.rate ⟨j, hj⟩ u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u)
    (hΛj : 1 ≤ T.path.rate ⟨j, hj⟩ u)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M) :
    ∃ dt : ℂ, HasDerivAt (fun v : ℝ => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
        (T.input (v : ℂ))).1 t) dt u ∧
      ‖dt‖ ≤ (Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * (m * A' * (2 / μ))) * T.path.rate ⟨j, hj⟩ u := by
  have hpt := fastPole_pointAt_eventually T g ν hν j t hnot hcolE
  have hfac : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t =
      fun w => Complex.exp (((fastExtension D).background w l) - (fastExtension D).background w (g.leadingNode c)) := by
    funext w
    show fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w = _
    rw [hslot]
    rfl
  rw [hfac] at hpt
  have hcolE' : ∀ᶠ v : ℝ in nhds u, ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ) := hcolE.mono fun v hv => hv.2
  obtain ⟨hφ, hφu, hφ'⟩ := fastPole_theta_node_deriv T (fastExtension D) (lead := g.leadingNode c) l B M hcolE' hcol0 hB hM
  have hfeq : f = ⟨flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
      fastPole_firstIndex_lt_of_pos ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ :=
    Fin.ext hf
  have hfpos : 0 < (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f := by
    rw [hfeq]
    exact fastPole_firstIndex_pos ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)
  have hjf : (⟨j, hj⟩ : Fin m) ≤ f := by
    show j ≤ (f : ℕ)
    rw [hf]
    unfold FlagPresentation.Early at hnot
    exact not_lt.mp hnot
  have hlow : ∀ x : Fin m, x < f → (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x = 0 := by
    intro x hx
    have := fastPole_firstIndex_zero_of_lt x.isLt (by rw [← hf]; exact hx)
    simpa using this
  have hLder : ∀ x : Fin m, HasDerivAt (fun v : ℝ => T.path.referenceLog x v) (T.path.rate x u) u := by
    intro x
    unfold FreePath.rate
    exact ((T.path.referenceLog_smooth x).differentiable (by simp)).differentiableAt.hasDerivAt
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM ⟨j, hj⟩)
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans (hA' f)
  have hK0 : 0 ≤ Real.exp (2 * B) := (Real.exp_pos _).le
  have hΛ0 : 0 ≤ T.path.rate ⟨j, hj⟩ u := by linarith
  have hμ2 : 2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f ≤ 2 / μ :=
    div_le_div_of_nonneg_left (by norm_num) hμ hμf
  have hsm : ((m : ℕ) : ℝ) * A' * Real.exp (-c') ≤
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f / 2 := by
    linarith
  have hpt' : ∀ᶠ v : ℝ in nhds u,
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t =
        Complex.exp (-∑ x, ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x : ℂ) *
          (Real.exp ((fun x (v : ℝ) => T.path.referenceLog x v) x v) : ℂ)) *
        (fun v : ℝ => Complex.exp ((fastExtension D).background (T.ordinary.value (v : ℂ)) l -
          (fastExtension D).background (T.ordinary.value (v : ℂ)) (g.leadingNode c))) v := by
    filter_upwards [hpt] with v hv
    exact hv
  obtain ⟨dt, hdt, hbd⟩ := fastPole_term_bound (fun x => (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x)
    (fun x v => T.path.referenceLog x v) (fun x => T.path.rate x u) u (fun x => hLder x)
    (fun v : ℝ => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)
    (fun v : ℝ => Complex.exp ((fastExtension D).background (T.ordinary.value (v : ℂ)) l -
          (fastExtension D).background (T.ordinary.value (v : ℂ)) (g.leadingNode c)))
    _ hφ hpt' f ⟨j, hj⟩ hfpos hjf hlow A' c' hA' (fun x hx => hgap x hx) hc' (by linarith)
    (fun x => hΛpos x) (fun x hx => hΛle x hx) hΛj (fun x => Real.exp_pos _)
    (Real.exp (2 * B)) (Real.exp (2 * B) * (2 * M))
    hφu (by simpa using hφ')
  refine ⟨dt, hdt, ?_⟩
  have hCφ0 : 0 ≤ Real.exp (2 * B) * (2 * M) := mul_nonneg hK0 (by linarith)
  have h3 : (m : ℝ) * A' * (2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f) ≤
      (m : ℝ) * A' * (2 / μ) := mul_le_mul_of_nonneg_left hμ2 (mul_nonneg (Nat.cast_nonneg m) hA0)
  have h4 : Real.exp (2 * B) * ((m : ℝ) * A' * (2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)) *
      T.path.rate ⟨j, hj⟩ u ≤ Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ)) * T.path.rate ⟨j, hj⟩ u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK0) hΛ0
  have h5 : Real.exp (2 * B) * (2 * M) ≤ Real.exp (2 * B) * (2 * M) * T.path.rate ⟨j, hj⟩ u :=
    le_mul_of_one_le_right hCφ0 hΛj
  calc ‖dt‖ ≤ Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) *
        ((m : ℝ) * A' * (2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)) *
          T.path.rate ⟨j, hj⟩ u := hbd
    _ ≤ Real.exp (2 * B) * (2 * M) * T.path.rate ⟨j, hj⟩ u +
        Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ)) * T.path.rate ⟨j, hj⟩ u := by linarith
    _ = (Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) *
        T.path.rate ⟨j, hj⟩ u := by ring

/-- The derivative of a theta-ordinary small argument along the real line is at most a fixed constant times the rate of
the owner band. -/
private theorem fastPole_slot_ord_deriv {A : PrimitiveFlagMap (.mixed S C) D} {Φ : MixedFastChartLibrary S}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t)
    (c : Fin 2)
    (hslot : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaOrdinary c)
    {u : ℝ} (f : Fin m)
    (hf : (f : ℕ) = flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t))
    (μ A' c' B M L K₁ : ℝ) (hμ : 0 < μ)
    (hμf : μ ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)
    (hA' : ∀ x, |(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x| ≤ A')
    (hc' : 0 ≤ c')
    (hgap : ∀ x : Fin m, f < x → T.path.referenceLog x u + c' ≤ T.path.referenceLog f u)
    (hsmall : (m : ℝ) * A' * Real.exp (-c') ≤ μ / 2)
    (hΛle : ∀ x : Fin m, f ≤ x → T.path.rate x u ≤ T.path.rate ⟨j, hj⟩ u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u)
    (hΛj : 1 ≤ T.path.rate ⟨j, hj⟩ u)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M)
    (hL0 : 0 ≤ L)
    (hLc : ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖)
    (hu : (u : ℂ) ∈ T.ordinary.domain)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hε1 : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ |M|)
    (hK₁ : ‖((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
      Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) (g.leadingNode c))‖ ≤ K₁) :
    ∃ dt : ℂ, HasDerivAt (fun v : ℝ => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
        (T.input (v : ℂ))).1 t) dt u ∧
      ‖dt‖ ≤ ((|M| + 1) * L * Real.exp B + K₁ * M + K₁ * ((m : ℝ) * A' * (2 / μ))) * T.path.rate ⟨j, hj⟩ u := by
  have hpt := fastPole_pointAt_eventually T g ν hν j t hnot hcolE
  have hfac : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t =
      fun w => ((fastChartData A).clock c).value w *
        Complex.exp (-(fastExtension D).background w (g.leadingNode c)) := by
    funext w
    show fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w = _
    rw [hslot]
    rfl
  simp only [hfac] at hpt
  have hcolE' : ∀ᶠ v : ℝ in nhds u, ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ) := hcolE.mono fun v hv => hv.2
  obtain ⟨Dv, hφ, hφ'⟩ := fastPole_theta_ord_deriv κ c T (g.leadingNode c) L B K₁ M hL0 hLc hu hpu hε1 hcolE'
    (hB _) (hM _) hK₁ hcol0
  have hfeq : f = ⟨flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
      fastPole_firstIndex_lt_of_pos ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ :=
    Fin.ext hf
  have hfpos : 0 < (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f := by
    rw [hfeq]
    exact fastPole_firstIndex_pos ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)
  have hjf : (⟨j, hj⟩ : Fin m) ≤ f := by
    show j ≤ (f : ℕ)
    rw [hf]
    unfold FlagPresentation.Early at hnot
    exact not_lt.mp hnot
  have hlow : ∀ x : Fin m, x < f → (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x = 0 := by
    intro x hx
    have := fastPole_firstIndex_zero_of_lt x.isLt (by rw [← hf]; exact hx)
    simpa using this
  have hLder : ∀ x : Fin m, HasDerivAt (fun v : ℝ => T.path.referenceLog x v) (T.path.rate x u) u := by
    intro x
    unfold FreePath.rate
    exact ((T.path.referenceLog_smooth x).differentiable (by simp)).differentiableAt.hasDerivAt
  have hK0 : 0 ≤ K₁ := (norm_nonneg _).trans hK₁
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM (g.leadingNode c))
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans (hA' f)
  have hBnn : 0 ≤ Real.exp B := (Real.exp_pos _).le
  have hΛ0 : 0 ≤ T.path.rate ⟨j, hj⟩ u := by linarith
  have hμ2 : 2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f ≤ 2 / μ :=
    div_le_div_of_nonneg_left (by norm_num) hμ hμf
  have hpt' : ∀ᶠ v : ℝ in nhds u,
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t =
        Complex.exp (-∑ x, ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x : ℂ) *
          (Real.exp ((fun x (v : ℝ) => T.path.referenceLog x v) x v) : ℂ)) *
        (fun v : ℝ => ((fastChartData A).clock c).value (T.ordinary.value (v : ℂ)) *
          Complex.exp (-(fastExtension D).background (T.ordinary.value (v : ℂ)) (g.leadingNode c))) v := by
    filter_upwards [hpt] with v hv
    exact hv
  obtain ⟨dt, hdt, hbd⟩ := fastPole_term_bound (fun x => (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x)
    (fun x v => T.path.referenceLog x v) (fun x => T.path.rate x u) u (fun x => hLder x)
    (fun v : ℝ => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)
    (fun v : ℝ => ((fastChartData A).clock c).value (T.ordinary.value (v : ℂ)) *
          Complex.exp (-(fastExtension D).background (T.ordinary.value (v : ℂ)) (g.leadingNode c)))
    Dv hφ hpt' f ⟨j, hj⟩ hfpos hjf hlow A' c' hA' (fun x hx => hgap x hx) hc'
    (by
      have hsm : ((m : ℕ) : ℝ) * A' * Real.exp (-c') ≤
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f / 2 := by
        linarith
      exact hsm)
    (fun x => hΛpos x) (fun x hx => hΛle x hx) hΛj (fun x => Real.exp_pos _)
    K₁ ((|M| + 1) * L * Real.exp B + K₁ * M) hK₁ hφ'
  refine ⟨dt, hdt, ?_⟩
  have hCφ0 : 0 ≤ (|M| + 1) * L * Real.exp B + K₁ * M := by
    have : 0 ≤ (|M| + 1) * L * Real.exp B := mul_nonneg (mul_nonneg (by positivity) hL0) hBnn
    have : 0 ≤ K₁ * M := mul_nonneg hK0 hMnn
    linarith
  have h3 : (m : ℝ) * A' * (2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f) ≤
      (m : ℝ) * A' * (2 / μ) := mul_le_mul_of_nonneg_left hμ2 (mul_nonneg (Nat.cast_nonneg m) hA0)
  have h4 : K₁ * ((m : ℝ) * A' * (2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)) *
      T.path.rate ⟨j, hj⟩ u ≤ K₁ * ((m : ℝ) * A' * (2 / μ)) * T.path.rate ⟨j, hj⟩ u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK0) hΛ0
  have h5 : (|M| + 1) * L * Real.exp B + K₁ * M ≤ ((|M| + 1) * L * Real.exp B + K₁ * M) * T.path.rate ⟨j, hj⟩ u :=
    le_mul_of_one_le_right hCφ0 hΛj
  calc ‖dt‖ ≤ ((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ *
        ((m : ℝ) * A' * (2 / (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)) *
          T.path.rate ⟨j, hj⟩ u := hbd
    _ ≤ ((|M| + 1) * L * Real.exp B + K₁ * M) * T.path.rate ⟨j, hj⟩ u +
        K₁ * ((m : ℝ) * A' * (2 / μ)) * T.path.rate ⟨j, hj⟩ u := by linarith
    _ = ((|M| + 1) * L * Real.exp B + K₁ * M + K₁ * ((m : ℝ) * A' * (2 / μ))) * T.path.rate ⟨j, hj⟩ u := by ring

/-- A retained coefficient times a small argument of the base presentation has a derivative along the real line bounded by
the common constant times the owner rate. Case analysis on the slot type: extracted slots vanish, theta slots are
bounded by the node and ordinary estimates, every other slot has zero theta coefficient. -/
private theorem fastPole_coeff_slot_deriv {A : PrimitiveFlagMap (.mixed S C) D} {Φ : MixedFastChartLibrary S}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1)
    (κc : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m) (c' : Fin 2)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) {u : ℝ}
    (f : Fin m)
    (hf : (f : ℕ) = flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t))
    (μ A' c'' B M L K₁ : ℝ) (hμ : 0 < μ)
    (hμf : μ ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)
    (hA' : ∀ x, |(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x| ≤ A')
    (hc'' : 0 ≤ c'')
    (hgap : ∀ x : Fin m, f < x → T.path.referenceLog x u + c'' ≤ T.path.referenceLog f u)
    (hsmall : (m : ℝ) * A' * Real.exp (-c'') ≤ μ / 2)
    (hΛle : ∀ x : Fin m, ⟨j, hj⟩ ≤ x → T.path.rate x u ≤ T.path.rate ⟨j, hj⟩ u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u)
    (hΛj : 1 ≤ T.path.rate ⟨j, hj⟩ u)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M)
    (hL0 : 0 ≤ L)
    (hLc : ∀ c : Fin 2, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κc.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κc.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖)
    (hu : (u : ℂ) ∈ T.ordinary.domain)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κc.radius)
    (hε1 : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ |M|)
    (hK₁ : ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (u : ℂ))‖ ≤ K₁) :
    ∃ dt : ℂ, HasDerivAt (fun v : ℝ => fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) dt u ∧
      ‖dt‖ ≤ ‖fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1‖ *
        ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
          (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u := by
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans (hA' ⟨j, hj⟩)
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM ⟨j, hj⟩)
  have hK0 : 0 ≤ K₁ := (norm_nonneg _).trans hK₁
  have hΛ0 : 0 ≤ T.path.rate ⟨j, hj⟩ u := by linarith
  have hmA : 0 ≤ (m : ℝ) * A' * (2 / μ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hA0) (by positivity)
  have hCnode0 : 0 ≤ Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ)) :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (mul_nonneg (Real.exp_pos _).le hmA)
  have hCord0 : 0 ≤ ((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)) :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hL0) (Real.exp_pos _).le)
      (mul_nonneg hK0 hMnn)) (mul_nonneg hK0 hmA)
  by_cases hE : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t
  · refine ⟨0, ?_, ?_⟩
    · have hfun : (fun v : ℝ => fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) =
          fun _ => (0 : ℂ) := by
        funext v
        simp [FlagPresentation.pointAt, hE]
      rw [hfun]
      exact hasDerivAt_const u 0
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg hCnode0 hCord0)) hΛ0
  generalize hs : ((fastSlotEquiv g).symm t).1 = s
  rcases s with _ | _ | l' | _ | _ | ⟨c₀, l₀⟩ | c₀ | c₀
  · refine ⟨0, ?_, by simp [fastThetaCoeff]⟩
    convert hasDerivAt_const u (0 : ℂ) using 1
    funext v
    simp [fastThetaCoeff]
  · refine ⟨0, ?_, by simp [fastThetaCoeff]⟩
    convert hasDerivAt_const u (0 : ℂ) using 1
    funext v
    simp [fastThetaCoeff]
  · refine ⟨0, ?_, by simp [fastThetaCoeff]⟩
    convert hasDerivAt_const u (0 : ℂ) using 1
    funext v
    simp [fastThetaCoeff]
  · refine ⟨0, ?_, by simp [fastThetaCoeff]⟩
    convert hasDerivAt_const u (0 : ℂ) using 1
    funext v
    simp [fastThetaCoeff]
  · refine ⟨0, ?_, by simp [fastThetaCoeff]⟩
    convert hasDerivAt_const u (0 : ℂ) using 1
    funext v
    simp [fastThetaCoeff]
  · have hjf' : (⟨j, hj⟩ : Fin m) ≤ f := by
      show j ≤ (f : ℕ)
      rw [hf]
      unfold FlagPresentation.Early at hE
      exact not_lt.mp hE
    obtain ⟨dt, hdt, hbd⟩ := fastPole_slot_node_deriv T g ν hν j hj t hE c₀ l₀ hs f hf μ A' c'' B M hμ hμf hA' hc''
      hgap hsmall (fun x hx => hΛle x (le_trans hjf' hx)) hΛpos hΛj hcolE hcol0 hB hM
    refine ⟨_, hdt.const_mul _, ?_⟩
    rw [norm_mul]
    calc ‖fastThetaCoeff g c' (FastSlot.thetaNode c₀ l₀)‖ * ‖dt‖
          ≤ ‖fastThetaCoeff g c' (FastSlot.thetaNode c₀ l₀)‖ *
              ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) * T.path.rate ⟨j, hj⟩ u) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ ≤ ‖fastThetaCoeff g c' (FastSlot.thetaNode c₀ l₀)‖ *
              (((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
                (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hΛ0) (norm_nonneg _)
        _ = _ := by ring
  · have hjf' : (⟨j, hj⟩ : Fin m) ≤ f := by
      show j ≤ (f : ℕ)
      rw [hf]
      unfold FlagPresentation.Early at hE
      exact not_lt.mp hE
    have hfacO : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (u : ℂ)) =
        ((fastChartData A).clock c₀).value (T.ordinary.value (u : ℂ)) *
          Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) (g.leadingNode c₀)) := by
      show fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1 _ = _
      rw [hs]
      rfl
    have hK' : ‖((fastChartData A).clock c₀).value (T.ordinary.value (u : ℂ)) *
        Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ)) (g.leadingNode c₀))‖ ≤ K₁ := by
      rw [← hfacO]
      exact hK₁
    obtain ⟨dt, hdt, hbd⟩ := fastPole_slot_ord_deriv T g κc ν hν j hj t hE c₀ hs f hf μ A' c'' B M L K₁ hμ hμf hA' hc''
      hgap hsmall (fun x hx => hΛle x (le_trans hjf' hx)) hΛpos hΛj hcolE hcol0 hB hM hL0 (hLc c₀) hu hpu hε1 hK'
    refine ⟨_, hdt.const_mul _, ?_⟩
    rw [norm_mul]
    calc ‖fastThetaCoeff g c' (FastSlot.thetaOrdinary c₀)‖ * ‖dt‖
          ≤ ‖fastThetaCoeff g c' (FastSlot.thetaOrdinary c₀)‖ *
              (((|M| + 1) * L * Real.exp B + K₁ * M + K₁ * ((m : ℝ) * A' * (2 / μ))) * T.path.rate ⟨j, hj⟩ u) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ ≤ ‖fastThetaCoeff g c' (FastSlot.thetaOrdinary c₀)‖ *
              (((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
                (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hΛ0) (norm_nonneg _)
        _ = _ := by ring
  · refine ⟨0, ?_, by simp [fastThetaCoeff]⟩
    convert hasDerivAt_const u (0 : ℂ) using 1
    funext v
    simp [fastThetaCoeff]

/-- Derivative of `1 + ∑ κ_t f_t` from termwise derivatives, with the summed norm bound. -/
private theorem fastPole_sum_one_hasDerivAt {cnt : ℕ} (κ : Fin cnt → ℂ) (f : Fin cnt → ℝ → ℂ) (dt : Fin cnt → ℂ)
    (Bd : Fin cnt → ℝ) (u : ℝ) (h : ∀ t, HasDerivAt (fun v => κ t * f t v) (dt t) u ∧ ‖dt t‖ ≤ Bd t) :
    HasDerivAt (fun v => 1 + ∑ t, κ t * f t v) (∑ t, dt t) u ∧ ‖∑ t, dt t‖ ≤ ∑ t, Bd t := by
  constructor
  · have hs : HasDerivAt (fun v => ∑ t, κ t * f t v) (∑ t, dt t) u := by
      have := HasDerivAt.sum (fun t (_ : t ∈ Finset.univ) => (h t).1)
      convert this using 1
      funext v
      simp [Finset.sum_apply]
    exact hs.const_add 1
  · refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun t _ => (h t).2

/-- Derivative of the quotient `f1 f2 / f3` at a point where the denominator is nonzero. -/
private theorem fastPole_quot_hasDerivAt (U U' N N' D D' : ℂ) (f1 f2 f3 : ℝ → ℂ) (u : ℝ)
    (hU : HasDerivAt f1 U' u) (hN : HasDerivAt f2 N' u) (hD : HasDerivAt f3 D' u) (hU0 : f1 u = U) (hN0 : f2 u = N)
    (hD0 : f3 u = D) (hD' : D ≠ 0) :
    HasDerivAt (fun v => f1 v * f2 v / f3 v) (((U' * N + U * N') * D - U * N * D') / D ^ 2) u := by
  have h := (hU.mul hN).div hD (by rw [hD0]; exact hD')
  simp only [Pi.mul_apply] at h
  rw [hU0, hN0, hD0] at h
  exact h

/-- Derivative of `mult · Re(Z W)` from the derivatives of the complex factors. -/
private theorem fastPole_re_mul_hasDerivAt (mult : ℝ) (Z W : ℝ → ℂ) (Z' W' : ℂ) (u : ℝ) (hZ : HasDerivAt Z Z' u)
    (hW : HasDerivAt W W' u) :
    HasDerivAt (fun v => mult * (Z v * W v).re) (mult * (Z' * W u + Z u * W').re) u := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hZ.mul hW)
  have h2 := h.const_mul mult
  simpa using h2

/-- A non-extracted inverse-slot argument is nonzero: it is a product of two exponentials. -/
private theorem fastPole_inv_slot_ne_zero {A : PrimitiveFlagMap (.mixed S C) D} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.ratioNode.val) (x : ComplexSpace (n + k)) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1
      (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinvslot : Q.inverseSlot = fastSlotEquiv g inv := rfl
  have hslotid : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
    rw [hinvslot]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inv)
  have hrow : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    rw [hslotid]
    rfl
  have hfirst : j ≤ flagFirstIndex (P.exponent Q.inverseSlot) := by
    rw [hrow]
    apply fastPole_flagFirstIndex_ge (by have := g.ratioNode.isLt; omega)
    intro l hl
    exact F.triangular g.ratioNode l (by
      rw [Fin.le_def]
      omega)
  have hnot : ¬ P.Early j Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge hfirst
  have hfac : ∀ w, P.factor Q.inverseSlot w = Complex.exp (-(fastExtension D).background w g.ratioNode) := by
    intro w
    show fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm Q.inverseSlot).1 w = _
    rw [hslotid]
    rfl
  have hslot : (P.pointAt j x).1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [FlagPresentation.pointAt, hnot]
  rw [hslot]
  unfold FlagPresentation.argument
  rw [hfac]
  unfold flagShiftFrom
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Every small argument of the base presentation at the owner band is at most `K₁ exp(-(μ/2) Z_f)` at a real point after
the start, where `f` is its leading coordinate. -/
private theorem fastPole_slot_small {A : PrimitiveFlagMap (.mixed S C) D} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) {u : ℝ}
    (hstart : T.path.start < u)
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (f : Fin m)
    (hf : (f : ℕ) = flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t))
    (μ A' c' K₁ : ℝ) (hμ : 0 < μ)
    (hμf : μ ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f)
    (hA' : ∀ x, |(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x| ≤ A')
    (hc' : 0 ≤ c')
    (hgap : ∀ x : Fin m, f < x → T.path.referenceLog x u + c' ≤ T.path.referenceLog f u)
    (hsmall : (m : ℝ) * A' * Real.exp (-c') ≤ μ / 2)
    (hK₁ : ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (u : ℂ))‖ ≤ K₁) :
    ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t‖ ≤
      K₁ * Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog f u))) := by
  have hK0 : 0 ≤ K₁ := (norm_nonneg _).trans hK₁
  by_cases hE : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t
  · have h0 : ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t = 0 := by
      simp [FlagPresentation.pointAt, hE]
    rw [h0, norm_zero]
    exact mul_nonneg hK0 (Real.exp_pos _).le
  have hfeq : f = ⟨flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
      fastPole_firstIndex_lt_of_pos ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ :=
    Fin.ext hf
  have hfpos : 0 < (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f := by
    rw [hfeq]
    exact fastPole_firstIndex_pos ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)
  have hlow : ∀ x : Fin m, x < f → (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x = 0 := by
    intro x hx
    have := fastPole_firstIndex_zero_of_lt x.isLt (by rw [← hf]; exact hx)
    simpa using this
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans (hA' f)
  have hsmall' : (m : ℝ) * A' * Real.exp (-c') ≤
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f / 2 := by linarith
  have hbound := fastPole_shift_norm_le T (fastExtension D) hstart hcol0
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) K₁ hK0
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (u : ℂ))) hK₁ f hfpos hlow A' c'
    hA0 (fun x _ => hA' x) (fun x hx => hgap x hx) hsmall'
  have hpt : ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t =
      flagShiftFrom (fastExtension D) 0 ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t)
        (T.input (u : ℂ)) * (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t
          (T.ordinary.value (u : ℂ)) := by
    simp only [FlagPresentation.pointAt, hE, if_false, FlagPresentation.argument, fastPole_ordPart_input]
  rw [hpt]
  have hZ0 : 0 ≤ Real.exp (T.path.referenceLog f u) := (Real.exp_pos _).le
  have hcmp : Real.exp (-((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f / 2 *
      Real.exp (T.path.referenceLog f u))) ≤ Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog f u))) := by
    apply Real.exp_le_exp.mpr
    have h1 : μ / 2 * Real.exp (T.path.referenceLog f u) ≤
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t f / 2 *
          Real.exp (T.path.referenceLog f u) :=
      mul_le_mul_of_nonneg_right (by linarith) hZ0
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hcmp hK0)

/-- Derivative of `mult · Re(Z · U N / D)` at a point where `D` is nonzero. -/
private theorem fastPole_assemble_hasDerivAt (mult : ℝ) (Z U N D : ℝ → ℂ) (Z' U' N' D' : ℂ) (u : ℝ)
    (hZ : HasDerivAt Z Z' u) (hU : HasDerivAt U U' u) (hN : HasDerivAt N N' u) (hD : HasDerivAt D D' u)
    (hD0 : D u ≠ 0) :
    HasDerivAt (fun v => mult * (Z v * (U v * N v / D v)).re)
      (mult * (Z' * (U u * N u / D u) +
        Z u * (((U' * N u + U u * N') * D u - U u * N u * D') / D u ^ 2)).re) u := by
  have hq := fastPole_quot_hasDerivAt (U u) U' (N u) N' (D u) D' U N D u hU hN hD rfl rfl rfl hD0
  exact fastPole_re_mul_hasDerivAt mult Z (fun v => U v * N v / D v) Z' _ u hZ hq

/-- Norm bounds of the quotient `U N / D` and of its derivative, from bounds on the factors and on `D` away from zero. -/
private theorem fastPole_quot_norm_bound (U U' N N' D D' : ℂ) (Ub Up Nb Nd Db Dd : ℝ)
    (hUb : ‖U‖ ≤ Ub) (hUp : ‖U'‖ ≤ Up) (hNb : ‖N‖ ≤ Nb) (hNd : ‖N'‖ ≤ Nd) (hDl : 1 / 2 ≤ ‖D‖)
    (hDu : ‖D‖ ≤ Db) (hDd : ‖D'‖ ≤ Dd) (hNb0 : 0 ≤ Nb) (hUb0 : 0 ≤ Ub) (hUp0 : 0 ≤ Up) (hNd0 : 0 ≤ Nd)
    (hDd0 : 0 ≤ Dd) (hDb0 : 0 ≤ Db) :
    ‖U * N / D‖ ≤ 2 * Ub * Nb ∧
      ‖((U' * N + U * N') * D - U * N * D') / D ^ 2‖ ≤
        4 * ((Up * Nb + Ub * Nd) * Db + Ub * Nb * Dd) := by
  have hD0 : 0 < ‖D‖ := by linarith
  constructor
  · rw [norm_div, norm_mul]
    have h1 : ‖U‖ * ‖N‖ ≤ Ub * Nb := mul_le_mul hUb hNb (norm_nonneg _) hUb0
    rw [div_le_iff₀ hD0]
    nlinarith [mul_nonneg hUb0 hNb0]
  · rw [norm_div, norm_pow]
    have hX : ‖(U' * N + U * N') * D - U * N * D'‖ ≤
        (Up * Nb + Ub * Nd) * Db + Ub * Nb * Dd := by
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖(U' * N + U * N') * D‖ ≤ (Up * Nb + Ub * Nd) * Db := by
        rw [norm_mul]
        refine mul_le_mul ?_ hDu (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hUp hNb (norm_nonneg _) hUp0)
          (mul_le_mul hUb hNd (norm_nonneg _) hUb0)
      have hb : ‖U * N * D'‖ ≤ Ub * Nb * Dd := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hUb hNb (norm_nonneg _) hUb0) hDd (norm_nonneg _) (by positivity)
      linarith
    have hD2 : (1 / 4 : ℝ) ≤ ‖D‖ ^ 2 := by nlinarith
    have hpos : 0 < ‖D‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [hX, norm_nonneg ((U' * N + U * N') * D - U * N * D')]

/-- `1 + ∑ κ_t y_t` has norm between `1/2` and `3/2` when the small terms are below `δ` with `∑ ‖κ_t‖ δ ≤ 1/2`. -/
private theorem fastPole_one_add_sum_bounds {cnt : ℕ} (κ y : Fin cnt → ℂ) (δ : ℝ) (hy : ∀ t, ‖y t‖ ≤ δ)
    (hκ : ∑ t, ‖κ t‖ * δ ≤ 1 / 2) (hδ : 0 ≤ δ) :
    1 / 2 ≤ ‖1 + ∑ t, κ t * y t‖ ∧ ‖1 + ∑ t, κ t * y t‖ ≤ 3 / 2 := by
  have hs : ‖∑ t, κ t * y t‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) hκ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
  have hup := norm_add_le (1 : ℂ) (∑ t, κ t * y t)
  have hlow := norm_sub_le (1 + ∑ t, κ t * y t) (∑ t, κ t * y t)
  rw [add_sub_cancel_right, norm_one] at hlow
  rw [norm_one] at hup
  constructor <;> linarith

/-- Near a real point after the start where the denominator of the retained ratio is nonzero, the ratio at the band point is
the exponential of the ratio node's reference logarithm times the unit and the quotient of the correction sums. -/
private theorem fastPole_formula_near {A : PrimitiveFlagMap (.mixed S C) D} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hjr : j ≤ g.ratioNode.val) {u : ℝ}
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ l, (fastExtension D).background (T.ordinary.value (v : ℂ)) l =
      (T.path.referenceBackground v l : ℂ))
    (hDc : ContinuousAt (fun v : ℝ => 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
        (complexOrdinaryPart (T.input (v : ℂ))) *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) u)
    (hD0 : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart (T.input (u : ℂ))) *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t ≠ 0) :
    ∀ᶠ v : ℝ in nhds u,
      (fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))) =
        (Real.exp (T.path.referenceLog g.ratioNode v) : ℂ) *
          (g.ratioUnit (fastExtension D) (T.ordinary.value (v : ℂ)) *
            (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (T.ordinary.value (v : ℂ)) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) /
            (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (T.ordinary.value (v : ℂ)) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)) := by
  filter_upwards [hcolE, hDc.eventually_ne hD0] with v hv hDv
  obtain ⟨hs, hb⟩ := hv
  have hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))) :=
    ⟨fastPole_inv_slot_ne_zero T g ν hν j hjr (T.input (v : ℂ)), hDv⟩
  rw [fastPole_value_real T g ν hν j hjr hs hb hreg]
  simp only [fastPole_ordPart_input]

/-- The correction sum `1 + ∑_t κ_t y_t` of the retained ratio has a derivative along the real line, bounded by the
sum of the coefficient sizes times the common constant times the owner rate. -/
private theorem fastPole_sum_deriv {A : PrimitiveFlagMap (.mixed S C) D} {Φ : MixedFastChartLibrary S}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1)
    (κc : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m) (c' : Fin 2) {u : ℝ}
    (fidx : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → Fin m)
    (hfidx : ∀ t, ((fidx t : Fin m) : ℕ) =
      flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t))
    (μ A' c'' B M L K₁ : ℝ) (hμ : 0 < μ)
    (hμf : ∀ t, μ ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t (fidx t))
    (hA' : ∀ t x, |(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x| ≤ A')
    (hc'' : 0 ≤ c'')
    (hgap : ∀ t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count, ∀ x : Fin m, fidx t < x → T.path.referenceLog x u + c'' ≤ T.path.referenceLog (fidx t) u)
    (hsmall : (m : ℝ) * A' * Real.exp (-c'') ≤ μ / 2)
    (hΛle : ∀ x : Fin m, ⟨j, hj⟩ ≤ x → T.path.rate x u ≤ T.path.rate ⟨j, hj⟩ u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u)
    (hΛj : 1 ≤ T.path.rate ⟨j, hj⟩ u)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M)
    (hL0 : 0 ≤ L)
    (hLc : ∀ c : Fin 2, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κc.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κc.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖)
    (hu : (u : ℂ) ∈ T.ordinary.domain)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κc.radius)
    (hε1 : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ |M|)
    (hK₁ : ∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (u : ℂ))‖ ≤ K₁) :
    ∃ dN : ℂ, HasDerivAt (fun v : ℝ => 1 + ∑ t, fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) dN u ∧
      ‖dN‖ ≤ (∑ t, ‖fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1‖) *
        ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
          (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u := by
  have hterm : ∀ t, ∃ dt : ℂ, HasDerivAt (fun v : ℝ => fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) dt u ∧
      ‖dt‖ ≤ ‖fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1‖ *
        ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
          (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u :=
    fun t => fastPole_coeff_slot_deriv T g κc ν hν j hj c' t (fidx t) (hfidx t) μ A' c'' B M L K₁ hμ (hμf t)
      (hA' t) hc'' (fun x hx => hgap t x hx) hsmall hΛle hΛpos hΛj hcolE hcol0 hB hM hL0 hLc hu hpu hε1 (hK₁ t)
  choose dt hdt hbd using hterm
  obtain ⟨h1, h2⟩ := fastPole_sum_one_hasDerivAt
    (fun t => fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1)
    (fun t v => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)
    dt (fun t => ‖fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1‖ *
        ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
          (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u)
    u (fun t => ⟨hdt t, hbd t⟩)
  refine ⟨∑ t, dt t, h1, h2.trans (le_of_eq ?_)⟩
  have hY : ∀ t, ‖fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1‖ *
        ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
          (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u =
      ‖fastThetaCoeff g c' ((fastSlotEquiv g).symm t).1‖ * (((Real.exp (2 * B) * (2 * M) +
          Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
          (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))) * T.path.rate ⟨j, hj⟩ u) := fun t => by ring
  rw [Finset.sum_congr rfl (fun t _ => hY t), ← Finset.sum_mul]
  ring

/-- Final norm chain: the real part of a leading-scale derivative is bounded by the owner-band scale and rate. -/
private theorem fastPole_final_bound (mult Zk Zj Λk Λj Ub WD : ℝ) (Z' Zc Wv Wd : ℂ) (hmult : 0 ≤ mult)
    (hZ' : ‖Z'‖ = Zk * Λk) (hZc : ‖Zc‖ = Zk) (hWv : ‖Wv‖ ≤ 3 * Ub) (hWd : ‖Wd‖ ≤ WD * Λj)
    (hZkZj : Zk ≤ Zj) (hΛkΛj : Λk ≤ Λj) (hZk0 : 0 ≤ Zk) (hΛk0 : 0 ≤ Λk) (hΛj0 : 0 ≤ Λj) (hUb0 : 0 ≤ Ub)
    (hWD0 : 0 ≤ WD) :
    |mult * (Z' * Wv + Zc * Wd).re| ≤ mult * (3 * Ub + WD) * Zj * Λj := by
  have hZj0 : 0 ≤ Zj := le_trans hZk0 hZkZj
  have h1 := norm_add_le (Z' * Wv) (Zc * Wd)
  rw [norm_mul, norm_mul] at h1
  have h2 : ‖Z'‖ * ‖Wv‖ ≤ (Zk * Λk) * (3 * Ub) := by
    rw [hZ']
    exact mul_le_mul_of_nonneg_left (hWv) (mul_nonneg hZk0 hΛk0)
  have h3 : ‖Zc‖ * ‖Wd‖ ≤ Zk * (WD * Λj) := by
    rw [hZc]
    exact mul_le_mul_of_nonneg_left hWd hZk0
  have a1 : Zk * Λk ≤ Zj * Λj := mul_le_mul hZkZj hΛkΛj hΛk0 hZj0
  have h4 : Zk * Λk * (3 * Ub) + Zk * (WD * Λj) ≤ Zj * Λj * (3 * Ub) + Zj * (WD * Λj) := by
    have b1 : Zk * Λk * (3 * Ub) ≤ Zj * Λj * (3 * Ub) :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have b2 : Zk * (WD * Λj) ≤ Zj * (WD * Λj) :=
      mul_le_mul_of_nonneg_right hZkZj (mul_nonneg hWD0 hΛj0)
    linarith
  calc |mult * (Z' * Wv + Zc * Wd).re| = mult * |(Z' * Wv + Zc * Wd).re| := by
        rw [abs_mul, abs_of_nonneg hmult]
    _ ≤ mult * ‖Z' * Wv + Zc * Wd‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hmult
    _ ≤ mult * (Zk * Λk * (3 * Ub) + Zk * (WD * Λj)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hmult
    _ ≤ mult * (Zj * Λj * (3 * Ub) + Zj * (WD * Λj)) := mul_le_mul_of_nonneg_left h4 hmult
    _ = mult * (3 * Ub + WD) * Zj * Λj := by ring

/-- The ratio unit along the real line: it is a constant times the exponential of a combination of chart backgrounds,
hence differentiable with derivative bounded by `3 M` times its size; its size is at most `|c| exp(3B)`. -/
private theorem fastPole_unit_deriv {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {W : PacketRequest m n k b} (T : PacketTest F n b W) {u : ℝ} (B M : ℝ)
    (hcolE : ∀ᶠ v : ℝ in nhds u, ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i =
      (T.path.referenceBackground u i : ℂ))
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M) :
    ∃ Du : ℂ, HasDerivAt (fun v : ℝ => g.ratioUnit (fastExtension D) (T.ordinary.value (v : ℂ))) Du u ∧
      ‖Du‖ ≤ 3 * M * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * B)) ∧
      ‖g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ))‖ ≤
        |(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * B) := by
  have hl := fastPole_bg_hasDerivAt T (fastExtension D) hcolE (g.leadingNode 1)
  have ho := fastPole_bg_hasDerivAt T (fastExtension D) hcolE (g.leadingNode (otherMixedClock 1))
  have hk := fastPole_bg_hasDerivAt T (fastExtension D) hcolE g.ratioNode
  have hψ := (hl.sub ho).sub hk
  have hexp := hψ.cexp
  have hU := hexp.const_mul ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ)
  have hz1 : ‖(fastExtension D).background (T.ordinary.value (u : ℂ)) (g.leadingNode 1)‖ ≤ B := by
    rw [hcol0, Complex.norm_real, Real.norm_eq_abs]
    exact hB _
  have hz2 : ‖(fastExtension D).background (T.ordinary.value (u : ℂ)) (g.leadingNode (otherMixedClock 1))‖ ≤ B := by
    rw [hcol0, Complex.norm_real, Real.norm_eq_abs]
    exact hB _
  have hz3 : ‖(fastExtension D).background (T.ordinary.value (u : ℂ)) g.ratioNode‖ ≤ B := by
    rw [hcol0, Complex.norm_real, Real.norm_eq_abs]
    exact hB _
  have hexpb := fastPole_norm_exp_three hz1 hz2 hz3
  have hdiff := fastPole_norm_three_casts (hM (g.leadingNode 1)) (hM (g.leadingNode (otherMixedClock 1)))
    (hM g.ratioNode)
  refine ⟨_, hU, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hexpb hdiff (norm_nonneg _)
      (Real.exp_pos _).le) (abs_nonneg _)) (le_of_eq ?_)
    ring
  · unfold MixedUnbalancedGeometry.ratioUnit
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hexpb (abs_nonneg _)

/-- At a real point after the common start, where the owner-band data are controlled, the lattice-multiplied retained ratio
is differentiable with derivative bounded by the stated constant times the scale and rate of the owner band. -/
private theorem fastPole_point {A : PrimitiveFlagMap (.mixed S C) D} {Φ : MixedFastChartLibrary S}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (g : MixedUnbalancedGeometry A 1)
    (κc : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m) (hjr : j ≤ g.ratioNode.val)
    (mult : ℝ) (hmult : 0 ≤ mult) {u : ℝ} (hu0 : T.geometry.commonStart < u)
    (hu : (u : ℂ) ∈ T.ordinary.domain)
    (hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ))
    (hcol0 : ∀ i, (fastExtension D).background (T.ordinary.value (u : ℂ)) i = (T.path.referenceBackground u i : ℂ))
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κc.radius)
    (B M L K₁ μ A' c'' : ℝ) (hμ : 0 < μ) (hc'' : 0 ≤ c'')
    (hB : ∀ i, |T.path.referenceBackground u i| ≤ B)
    (hM : ∀ i, |deriv (fun w : ℝ => T.path.referenceBackground w i) u| ≤ M)
    (hε1 : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ |M|)
    (hL0 : 0 ≤ L)
    (hLc : ∀ c : Fin 2, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κc.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κc.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖)
    (fidx : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → Fin m)
    (hfidx : ∀ t, ((fidx t : Fin m) : ℕ) =
      flagFirstIndex ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t))
    (hμf : ∀ t, μ ≤ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t (fidx t))
    (hA' : ∀ t x, |(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t x| ≤ A')
    (hsmall : (m : ℝ) * A' * Real.exp (-c'') ≤ μ / 2)
    (hgap : ∀ t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count, ∀ x : Fin m,
      fidx t < x → T.path.referenceLog x u + c'' ≤ T.path.referenceLog (fidx t) u)
    (hgapR : ∀ i x : Fin m, i < x → T.path.referenceLog x u + c'' ≤ T.path.referenceLog i u)
    (hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u)
    (hΛj : 1 ≤ T.path.rate ⟨j, hj⟩ u)
    (hK₁ : ∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t (T.ordinary.value (u : ℂ))‖ ≤ K₁)
    (hsm : ∀ f : Fin m, K₁ * Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog f u))) ≤
      1 / (2 * ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
        (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖) + 1))) :
    DifferentiableAt ℝ (fun v : ℝ => mult * ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ)))).re) u ∧
      |deriv (fun v : ℝ => mult * ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ)))).re) u| ≤
        mult * (3 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * B)) +
          (27 * M * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * B)) +
            6 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * B)) *
              ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
                (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖)) *
              ((Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
                (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ)))))) *
          T.path.scale ⟨j, hj⟩ u * T.path.rate ⟨j, hj⟩ u := by
  have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu0
  have hLder : ∀ x : Fin m, HasDerivAt (fun v : ℝ => T.path.referenceLog x v) (T.path.rate x u) u := by
    intro x
    unfold FreePath.rate
    exact ((T.path.referenceLog_smooth x).differentiable (by simp)).differentiableAt.hasDerivAt
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM ⟨j, hj⟩)
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans (hA' (fastPoleRatio g (fastExtension D)).inverseSlot ⟨j, hj⟩)
  have hK0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ (fastPoleRatio g (fastExtension D)).inverseSlot)
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hB ⟨j, hj⟩)
  have hΛle : ∀ x : Fin m, (⟨j, hj⟩ : Fin m) ≤ x → T.path.rate x u ≤ T.path.rate ⟨j, hj⟩ u :=
    fun x hx => fastPole_rate_le_of_le T true hu0 hx
  have hcolE' : ∀ᶠ v : ℝ in nhds u, ∀ i, (fastExtension D).background (T.ordinary.value (v : ℂ)) i =
      (T.path.referenceBackground v i : ℂ) := hcolE.mono fun v hv => hv.2
  -- the correction-sum constants (opaque variables with defining equations)
  obtain ⟨Θn, hΘn⟩ : ∃ x : ℝ, x = ∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ := ⟨_, rfl⟩
  obtain ⟨Θd, hΘd⟩ : ∃ x : ℝ, x = ∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖ :=
    ⟨_, rfl⟩
  have hΘn0 : 0 ≤ Θn := by rw [hΘn]; exact Finset.sum_nonneg fun t _ => norm_nonneg _
  have hΘd0 : 0 ≤ Θd := by rw [hΘd]; exact Finset.sum_nonneg fun t _ => norm_nonneg _
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 1 / (2 * (Θn + Θd + 1)) := ⟨_, rfl⟩
  have hpos2 : 0 < 2 * (Θn + Θd + 1) := by linarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact le_of_lt (one_div_pos.mpr hpos2)
  have hsmδ : ∀ f : Fin m, K₁ * Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog f u))) ≤ δ := by
    intro f
    rw [hδ, hΘn, hΘd]
    exact hsm f
  -- the small arguments at u
  have hyu : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t‖ ≤ δ := by
    intro t
    by_cases hE : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t
    · have h0 : ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t = 0 := by
        simp [FlagPresentation.pointAt, hE]
      rw [h0, norm_zero]
      exact hδ0
    · exact (fastPole_slot_small T g ν hν j hj t hstart hcol0 (fidx t) (hfidx t) μ A' c'' K₁ hμ (hμf t)
        (hA' t) hc'' (fun x hx => hgap t x hx) hsmall (hK₁ t)).trans (hsmδ (fidx t))
  have hΘnδ : ∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ * δ ≤ 1 / 2 := by
    rw [← Finset.sum_mul, ← hΘn, hδ, mul_one_div, div_le_iff₀ hpos2]
    linarith
  have hΘdδ : ∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖ * δ ≤ 1 / 2 := by
    rw [← Finset.sum_mul, ← hΘd, hδ, mul_one_div, div_le_iff₀ hpos2]
    linarith
  obtain ⟨hNlo, hNhi⟩ := fastPole_one_add_sum_bounds
    (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
    (fun t => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t) δ hyu
    hΘnδ hδ0
  obtain ⟨hDlo, hDhi⟩ := fastPole_one_add_sum_bounds
    (fun t => fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1)
    (fun t => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t) δ hyu
    hΘdδ hδ0
  -- derivatives of the correction sums
  obtain ⟨dN, hdN, hdNb⟩ := fastPole_sum_deriv T g κc ν hν j hj 1 fidx hfidx μ A' c'' B M L K₁ hμ hμf hA' hc''
    hgap hsmall hΛle hΛpos hΛj hcolE hcol0 hB hM hL0 hLc hu hpu hε1 hK₁
  obtain ⟨dD, hdD, hdDb⟩ := fastPole_sum_deriv T g κc ν hν j hj (otherMixedClock 1) fidx hfidx μ A' c'' B M L K₁ hμ hμf hA' hc''
    hgap hsmall hΛle hΛpos hΛj hcolE hcol0 hB hM hL0 hLc hu hpu hε1 hK₁
  -- the retained unit
  obtain ⟨Du, hdU, hDUb, hUb⟩ := fastPole_unit_deriv g T B M hcolE' hcol0 hB hM
  -- the leading scale
  have hZ : HasDerivAt (fun v : ℝ => (Real.exp (T.path.referenceLog g.ratioNode v) : ℂ))
      ((Real.exp (T.path.referenceLog g.ratioNode u) * T.path.rate g.ratioNode u : ℝ) : ℂ) u :=
    ((hLder g.ratioNode).exp).ofReal_comp
  -- the formula near u
  have hDc : ContinuousAt (fun v : ℝ => 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
      (complexOrdinaryPart (T.input (v : ℂ))) *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) u :=
    hdD.continuousAt
  have hD0 : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart (T.input (u : ℂ))) *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t ≠ 0 := by
    intro h
    have h' := hDlo
    change 1 / 2 ≤ ‖1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t‖ at h'
    have h2 : (1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (u : ℂ))).1 t) = 0 := h
    rw [h2, norm_zero] at h'
    norm_num at h'
  have hformula := fastPole_formula_near T g ν hν j hjr hcolE hDc hD0
  have heq : (fun v : ℝ => mult * ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ)))).re) =ᶠ[nhds u]
      (fun v : ℝ => mult * ((Real.exp (T.path.referenceLog g.ratioNode v) : ℂ) *
        (g.ratioUnit (fastExtension D) (T.ordinary.value (v : ℂ)) *
          (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) /
          (1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t))).re) := by
    filter_upwards [hformula] with v hv
    rw [hv]
    rfl
  -- the unit, correction sums and leading scale at u
  have hdU' := hdU
  have hD0' : (fun v : ℝ => 1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t) u ≠ 0 := hD0
  have hA := fastPole_assemble_hasDerivAt mult
    (fun v : ℝ => (Real.exp (T.path.referenceLog g.ratioNode v) : ℂ))
    (fun v : ℝ => g.ratioUnit (fastExtension D) (T.ordinary.value (v : ℂ)))
    (fun v : ℝ => 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)
    (fun v : ℝ => 1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 *
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j (T.input (v : ℂ))).1 t)
    ((Real.exp (T.path.referenceLog g.ratioNode u) * T.path.rate g.ratioNode u : ℝ) : ℂ) Du dN dD u hZ hdU hdN hdD
    hD0'
  have hX := hA.congr_of_eventuallyEq heq
  refine ⟨hX.differentiableAt, ?_⟩
  rw [hX.deriv]
  -- constants
  obtain ⟨Ub, hUb_def⟩ : ∃ x : ℝ, x = |(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| *
      Real.exp (3 * B) := ⟨_, rfl⟩
  obtain ⟨Cy, hCy_def⟩ : ∃ x : ℝ, x = (Real.exp (2 * B) * (2 * M) + Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ))) +
      (((|M| + 1) * L * Real.exp B + K₁ * M) + K₁ * ((m : ℝ) * A' * (2 / μ))) := ⟨_, rfl⟩
  have hUb0 : 0 ≤ Ub := by rw [hUb_def]; exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hmA : 0 ≤ (m : ℝ) * A' * (2 / μ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hA0) (by positivity)
  have hCy0 : 0 ≤ Cy := by
    rw [hCy_def]
    have h1 : 0 ≤ Real.exp (2 * B) * (2 * M) := mul_nonneg (Real.exp_pos _).le (by linarith)
    have h2 : 0 ≤ Real.exp (2 * B) * ((m : ℝ) * A' * (2 / μ)) := mul_nonneg (Real.exp_pos _).le hmA
    have h3 : 0 ≤ (|M| + 1) * L * Real.exp B + K₁ * M :=
      add_nonneg (mul_nonneg (mul_nonneg (by positivity) hL0) (Real.exp_pos _).le) (mul_nonneg hK0 hMnn)
    have h4 : 0 ≤ K₁ * ((m : ℝ) * A' * (2 / μ)) := mul_nonneg hK0 hmA
    linarith
  -- the quotient bounds at u
  rw [← hΘn, ← hΘd, ← hUb_def, ← hCy_def]
  rw [← hΘn, ← hCy_def] at hdNb
  rw [← hΘd, ← hCy_def] at hdDb
  have hq := fastPole_quot_norm_bound (g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ)))
    Du _ dN _ dD Ub (3 * M * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| *
      Real.exp (3 * B))) (3 / 2) (Θn * Cy * T.path.rate ⟨j, hj⟩ u) (3 / 2) (Θd * Cy * T.path.rate ⟨j, hj⟩ u)
    (by rw [hUb_def]; exact hUb) hDUb hNhi hdNb hDlo hDhi hdDb
    (by norm_num) hUb0
    (mul_nonneg (mul_nonneg (by norm_num) hMnn) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
    (mul_nonneg (mul_nonneg hΘn0 hCy0) (hΛpos _)) (mul_nonneg (mul_nonneg hΘd0 hCy0) (hΛpos _)) (by norm_num)
  obtain ⟨hWb, hW'b⟩ := hq
  rw [← hUb_def] at hW'b
  obtain ⟨Zk, hZk⟩ : ∃ x : ℝ, x = Real.exp (T.path.referenceLog g.ratioNode u) := ⟨_, rfl⟩
  obtain ⟨Λk, hΛk⟩ : ∃ x : ℝ, x = T.path.rate g.ratioNode u := ⟨_, rfl⟩
  obtain ⟨Zj, hZj⟩ : ∃ x : ℝ, x = T.path.scale ⟨j, hj⟩ u := ⟨_, rfl⟩
  obtain ⟨Λj, hΛj_def⟩ : ∃ x : ℝ, x = T.path.rate ⟨j, hj⟩ u := ⟨_, rfl⟩
  have hZk0 : 0 ≤ Zk := by rw [hZk]; exact (Real.exp_pos _).le
  have hΛk0 : 0 ≤ Λk := by rw [hΛk]; exact hΛpos _
  have hΛj1 : 1 ≤ Λj := by rw [hΛj_def]; exact hΛj
  have hΛj0 : 0 ≤ Λj := by linarith
  have hjle : (⟨j, hj⟩ : Fin m) ≤ g.ratioNode := Fin.le_def.mpr hjr
  have hΛkle : Λk ≤ Λj := by
    rw [hΛk, hΛj_def]
    exact fastPole_rate_le_of_le T true hu0 hjle
  have hZkle : Zk ≤ Zj := by
    rw [hZk, hZj]
    show Real.exp (T.path.referenceLog g.ratioNode u) ≤ Real.exp (T.path.referenceLog ⟨j, hj⟩ u)
    rcases eq_or_lt_of_le hjle with heq | hlt
    · exact le_of_eq (by rw [heq])
    · have h := hgapR ⟨j, hj⟩ g.ratioNode hlt
      exact Real.exp_le_exp.mpr (by linarith)
  have hZj0 : 0 ≤ Zj := by rw [hZj]; exact (Real.exp_pos _).le
  -- norms of the leading derivative and the leading value
  have hZ'n : ‖((Real.exp (T.path.referenceLog g.ratioNode u) * T.path.rate g.ratioNode u : ℝ) : ℂ)‖ = Zk * Λk := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΛpos _)), hZk, hΛk]
  have hZun : ‖(Real.exp (T.path.referenceLog g.ratioNode u) : ℂ)‖ = Zk := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hZk]
  -- the quotient bound for the value and its derivative
  have hWD : 4 * ((3 * M * Ub * (3 / 2) + Ub * (Θn * Cy * Λj)) * (3 / 2) + Ub * (3 / 2) * (Θd * Cy * Λj)) ≤
      (27 * M * Ub + 6 * Ub * (Θn + Θd) * Cy) * Λj := by
    have h9 : 27 * M * Ub ≤ 27 * M * Ub * Λj :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hMnn) hUb0) hΛj1
    have e : (27 * M * Ub + 6 * Ub * (Θn + Θd) * Cy) * Λj =
        27 * M * Ub * Λj + 6 * Ub * (Θn + Θd) * Cy * Λj := by ring
    have e2 : 4 * ((3 * M * Ub * (3 / 2) + Ub * (Θn * Cy * Λj)) * (3 / 2) + Ub * (3 / 2) * (Θd * Cy * Λj)) =
        27 * M * Ub + 6 * Ub * (Θn + Θd) * Cy * Λj := by ring
    rw [e, e2]
    linarith
  have hWD0 : 0 ≤ 27 * M * Ub + 6 * Ub * (Θn + Θd) * Cy := by
    have : 0 ≤ Θn + Θd := by linarith
    have h1 : 0 ≤ 27 * M * Ub := mul_nonneg (mul_nonneg (by norm_num) hMnn) hUb0
    have h2 : 0 ≤ 6 * Ub * (Θn + Θd) * Cy :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUb0) this) hCy0
    linarith
  rw [← hZj, ← hΛj_def]
  rw [← hΛj_def] at hW'b
  exact fastPole_final_bound mult Zk Zj Λk Λj Ub (27 * M * Ub + 6 * Ub * (Θn + Θd) * Cy) _ _ _ _ hmult
    hZ'n hZun (by linarith [hWb]) (hW'b.trans hWD) hZkle hΛkle hZk0 hΛk0 hΛj0 hUb0 hWD0

/-- A product of a bounded factor and an exponential of minus a large multiple is at most `δ`. -/
private theorem fastPole_small_exp (K δ μ Z : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hμ : 0 < μ)
    (hZ : 2 * (K + 1) / (μ * δ) ≤ Z) : K * Real.exp (-(μ / 2 * Z)) ≤ δ := by
  have hμ2 : 0 < μ / 2 := by positivity
  have e : (K + 1) / δ = μ / 2 * (2 * (K + 1) / (μ * δ)) := by
    field_simp
  have hxK : (K + 1) / δ ≤ μ / 2 * Z := by
    rw [e]
    exact mul_le_mul_of_nonneg_left hZ hμ2.le
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hxpos : 0 < μ / 2 * Z := mul_pos hμ2 hZpos
  have hE : μ / 2 * Z * Real.exp (-(μ / 2 * Z)) ≤ 1 := by
    have hx' : μ / 2 * Z ≤ Real.exp (μ / 2 * Z) := by linarith [Real.add_one_le_exp (μ / 2 * Z)]
    calc μ / 2 * Z * Real.exp (-(μ / 2 * Z)) ≤ Real.exp (μ / 2 * Z) * Real.exp (-(μ / 2 * Z)) :=
          mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hδx : K + 1 ≤ δ * (μ / 2 * Z) := by
    have := (div_le_iff₀ hδ).mp hxK
    linarith
  by_contra hcon
  push Not at hcon
  have h1 : δ * (μ / 2 * Z) < K * Real.exp (-(μ / 2 * Z)) * (μ / 2 * Z) :=
    mul_lt_mul_of_pos_right hcon hxpos
  have h2 : K * (μ / 2 * Z * Real.exp (-(μ / 2 * Z))) ≤ K := mul_le_of_le_one_right hK hE
  have h3 : K * Real.exp (-(μ / 2 * Z)) * (μ / 2 * Z) = K * (μ / 2 * Z * Real.exp (-(μ / 2 * Z))) := by ring
  linarith

/-- Points of the chart ball of the fast extension lie in the restricted chart domain. -/
private theorem fastPole_ball_mem_restrict {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
    {Φ : MixedFastChartLibrary S} (κc : MixedFastConstants g Φ) {w : ComplexSpace n}
    (hw : w ∈ Metric.ball (fun i => (b i : ℂ)) κc.radius) :
    w ∈ ((fastExtension D).restrict κc.radius κc.radius_pos).domain := by
  have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κc.radius) :=
    Metric.ball_subset_ball (by linarith [κc.radius_pos]) hw
  have h := κc.ball_inside hw4
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
  exact ⟨h.1.1.1, hw⟩

/-- The real ray after the common start of a controlled chart test lies in its ordinary domain, its ordinary values there
lie in the box, and the chart backgrounds there are the real reference backgrounds. Copy of the real-column lemma of the
chart-real-column module. -/
private theorem fastPole_real_column {W : PacketRequest m n k b} {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ} {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    (u : ℂ) ∈ T.ordinary.domain ∧ T.ordinary.value u ∈ box ∧
      ∀ l, E.background (T.ordinary.value u) l = (T.path.referenceBackground u l : ℂ) := by
  let j₀ : Fin m := ⟨0, hm⟩
  have hroom : (u : ℂ) ∈ (T.geometry.room true j₀).domain := by
    apply T.geometry.root_ray j₀ (by rfl) true u
    rw [T.geometry.common_start true j₀]
    exact hu
  have hordinary := T.room_ordinary_range hroom
  refine ⟨hordinary.1, hT.1 true j₀ (u : ℂ) hroom, ?_⟩
  intro l
  have hdrift := hT.2.2.2.2.2.1 true j₀ (u : ℂ) hroom (by simp) l
  have hnorm :
      ‖E.background (T.ordinary.value u) l - (T.path.referenceBackground u l : ℂ)‖ ≤ 0 := by
    simpa using hdrift
  have hsub : E.background (T.ordinary.value u) l - (T.path.referenceBackground u l : ℂ) = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  exact sub_eq_zero.mp hsub

/-- The slot factors of the fast presentation are bounded uniformly on the closed chart ball. Continuity comes from the
analyticity of the slot factors on the ordinary domain, which contains the closed ball. -/
private theorem fastPole_factor_bound {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
    {Φ : MixedFastChartLibrary S} (κc : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) κc.radius,
      ∀ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w‖ ≤ K₁ := by
  classical
  have hclosed : Metric.closedBall (fun i => (b i : ℂ)) κc.radius ⊆ (fastChartData A).ordinaryDomain := by
    have hsub : Metric.closedBall (fun i => (b i : ℂ)) κc.radius ⊆
        Metric.ball (fun i => (b i : ℂ)) (4 * κc.radius) :=
      Metric.closedBall_subset_ball (by linarith [κc.radius_pos])
    exact hsub.trans (by simpa using κc.ball_inside)
  have hcont : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
      ContinuousOn (fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1)
        (Metric.closedBall (fun i => (b i : ℂ)) κc.radius) := fun t =>
    (fastSlotFactor_analytic g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1).continuousOn.mono
      hclosed
  choose Kt hKt using fun t : Fin (Fintype.card (FastSlotIndex g)) =>
    (isCompact_closedBall (fun i => (b i : ℂ)) κc.radius).exists_bound_of_continuousOn (hcont t)
  refine ⟨∑ t, |Kt t|, fun w hw t => ?_⟩
  have hbound := hKt t w hw
  calc
    ‖fastSlotFactor g (fastChartData A) (fastOmega S) ν ((fastSlotEquiv g).symm t).1 w‖ ≤ Kt t := hbound
    _ ≤ |Kt t| := le_abs_self _
    _ ≤ ∑ t', |Kt t'| :=
      Finset.single_le_sum (f := fun t' => |Kt t'|) (fun t' _ => abs_nonneg _) (Finset.mem_univ t)

/-- The real lattice sweeps have speed at most a constant times the owner band's scale times its rate, at every
ready real point after the common start of the rooms of a controlled test, with the constant chosen before the
threshold. Source: `02-flags.tex:866–868,900–916`; `08-mixed.tex:611–644`. -/
theorem fastPreChart_pole_slope (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m), g.leadingNode 1 < j → j ≤ g.ratioNode →
      ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Cd : ℝ, 0 ≤ Cd ∧ ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ChartComparison e) ∧
            ∀ (T : PacketTest F n b W),
              ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                ∀ (i : Fin (fastPoleLattices S ν).count) (u : ℝ), T.geometry.commonStart < u →
                  H.Ready T.path u →
                  DifferentiableAt ℝ (fun v : ℝ => (fastPoleLattices S ν).multiple i *
                      ((fastPoleRatio g (fastExtension D)).value
                        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                          (T.input (Complex.ofReal v)))).re) u ∧
                  |deriv (fun v : ℝ => (fastPoleLattices S ν).multiple i *
                      ((fastPoleRatio g (fastExtension D)).value
                        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                          (T.input (Complex.ofReal v)))).re) u| ≤
                    Cd * T.path.scale j u * T.path.rate j u := by
  intro ν hν j hjl hjr W hW M pw εm
  have hj : j.val < m := j.isLt
  have hm : 0 < m := by omega
  set P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hP
  -- the leading coordinate of each small argument
  obtain ⟨fidx, hfidx⟩ : ∃ f : Fin P.count → Fin m, ∀ t, (f t : ℕ) = flagFirstIndex (P.exponent t) :=
    ⟨fun t => ⟨flagFirstIndex (P.exponent t), fastPole_firstIndex_lt_of_pos (P.exponent_positive t)⟩, fun t => rfl⟩
  have hg : ∀ t, 0 < P.exponent t (fidx t) := by
    intro t
    have e : fidx t = ⟨flagFirstIndex (P.exponent t), fastPole_firstIndex_lt_of_pos (P.exponent_positive t)⟩ :=
      Fin.ext (hfidx t)
    rw [e]
    exact fastPole_firstIndex_pos (P.exponent_positive t)
  -- the decay rate μ of the leading coefficients
  obtain ⟨μ, hμdef⟩ : ∃ x : ℝ, x = 1 / (1 + ∑ t, 1 / P.exponent t (fidx t)) := ⟨_, rfl⟩
  have hSnn : 0 ≤ ∑ t, 1 / P.exponent t (fidx t) :=
    Finset.sum_nonneg fun t _ => (one_div_pos.mpr (hg t)).le
  have hμ0 : 0 < μ := by
    rw [hμdef]
    apply div_pos one_pos
    linarith
  have hμle : ∀ t, μ ≤ P.exponent t (fidx t) := by
    intro t
    rw [hμdef, div_le_iff₀ (by linarith)]
    have h1 : 1 / P.exponent t (fidx t) ≤ ∑ s, 1 / P.exponent s (fidx s) :=
      Finset.single_le_sum (f := fun s => 1 / P.exponent s (fidx s))
        (fun s _ => (one_div_pos.mpr (hg s)).le) (Finset.mem_univ t)
    have h2 := mul_le_mul_of_nonneg_left h1 (hg t).le
    rw [mul_one_div_cancel (hg t).ne'] at h2
    rw [mul_add, mul_one]
    linarith [hg t]
  -- the uniform bound of the exponents
  obtain ⟨A', hA'def⟩ : ∃ x : ℝ, x = ∑ t, ∑ x : Fin m, |P.exponent t x| := ⟨_, rfl⟩
  have hA'bd : ∀ t x, |P.exponent t x| ≤ A' := by
    intro t x
    rw [hA'def]
    calc |P.exponent t x| ≤ ∑ y, |P.exponent t y| :=
          Finset.single_le_sum (f := fun y => |P.exponent t y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
      _ ≤ ∑ s, ∑ y, |P.exponent s y| :=
          Finset.single_le_sum (f := fun s => ∑ y, |P.exponent s y|)
            (fun s _ => Finset.sum_nonneg fun y _ => abs_nonneg _) (Finset.mem_univ t)
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans (hA'bd (fastPoleRatio g (fastExtension D)).inverseSlot ⟨j.val, hj⟩)
  -- the gap constant
  obtain ⟨c'', hc''def⟩ : ∃ x : ℝ, x = max 0 (Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ)) := ⟨_, rfl⟩
  have hc''0 : 0 ≤ c'' := by rw [hc''def]; exact le_max_left _ _
  have hsmall : (m : ℝ) * A' * Real.exp (-c'') ≤ μ / 2 := by
    have hXpos : 0 < 2 * ((m : ℝ) + 1) * (A' + 1) / μ :=
      div_pos (mul_pos (mul_pos two_pos (by positivity)) (by linarith)) hμ0
    have hexp : Real.exp (-c'') ≤ (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ := by
      have hc : Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ) ≤ c'' := by
        rw [hc''def]; exact le_max_right _ _
      calc Real.exp (-c'') ≤ Real.exp (-Real.log (2 * ((m : ℝ) + 1) * (A' + 1) / μ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hXpos]
    have hmA : (m : ℝ) * A' ≤ ((m : ℝ) + 1) * (A' + 1) := by
      have e : ((m : ℝ) + 1) * (A' + 1) = (m : ℝ) * A' + (m : ℝ) + A' + 1 := by ring
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    calc (m : ℝ) * A' * Real.exp (-c'') ≤ (m : ℝ) * A' * (2 * ((m : ℝ) + 1) * (A' + 1) / μ)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (Nat.cast_nonneg m) hA0)
      _ = (m : ℝ) * A' * μ / (2 * ((m : ℝ) + 1) * (A' + 1)) := by rw [inv_div]; ring
      _ ≤ μ / 2 := by
          have hden : 0 < 2 * ((m : ℝ) + 1) * (A' + 1) := mul_pos (mul_pos two_pos (by positivity)) (by linarith)
          rw [div_le_iff₀ hden]
          have := mul_le_mul_of_nonneg_left hmA hμ0.le
          nlinarith [this]
  -- the factor bound
  obtain ⟨K₁, hK₁⟩ := fastPole_factor_bound κ ν
  have hK₁pt : ∀ w ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius, ∀ t, ‖P.factor t w‖ ≤ K₁ :=
    fun w hw t => hK₁ w (Metric.ball_subset_closedBall hw) t
  have hK0 : 0 ≤ K₁ := (norm_nonneg _).trans
    (hK₁pt _ (Metric.mem_ball_self κ.radius_pos) (fastPoleRatio g (fastExtension D)).inverseSlot)
  -- the clock Lipschitz constant
  choose Lc hLc0 hLc using fun c : Fin 2 => fastPole_clock_lipschitz κ c
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ, x = ∑ c, Lc c := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; exact Finset.sum_nonneg fun c _ => hLc0 c
  have hLc' : ∀ c : Fin 2, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤ L * ‖w - w'‖ := by
    intro c w hw w' hw'
    have hc : Lc c ≤ L := by
      rw [hLdef]
      exact Finset.single_le_sum (f := Lc) (fun c' _ => hLc0 c') (Finset.mem_univ c)
    exact (hLc c w hw w' hw').trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  -- the owner-band constants
  obtain ⟨δ, hδdef⟩ : ∃ x : ℝ, x = 1 / (2 * ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
      (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖) + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    have h1 : 0 ≤ ∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ :=
      Finset.sum_nonneg fun t _ => norm_nonneg _
    have h2 : 0 ≤ ∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖ :=
      Finset.sum_nonneg fun t _ => norm_nonneg _
    apply one_div_pos.mpr
    linarith
  obtain ⟨Zmin, hZmin⟩ : ∃ x : ℝ, x = 2 * (K₁ + 1) / (μ * δ) := ⟨_, rfl⟩
  have hZmin0 : 0 < Zmin := by
    rw [hZmin]
    apply div_pos (by linarith) (mul_pos hμ0 hδ0)
  -- the common threshold level
  obtain ⟨Cl, hCl⟩ : ∃ x : ℝ, x = max 1 (Real.log Zmin) := ⟨_, rfl⟩
  have hClge1 : 1 ≤ Cl := by rw [hCl]; exact le_max_left _ _
  have hClZ : Real.log Zmin ≤ Cl := by rw [hCl]; exact le_max_right _ _
  obtain ⟨Mp, hMp⟩ : ∃ x : ℝ, x = max M 0 := ⟨_, rfl⟩
  have hMp0 : 0 ≤ Mp := by rw [hMp]; exact le_max_right _ _
  have hMleMp : M ≤ Mp := by rw [hMp]; exact le_max_left _ _
  -- the constant of the derivative bound
  obtain ⟨Cd, hCd⟩ : ∃ x : ℝ, x = (∑ i : Fin (fastPoleLattices S ν).count, (fastPoleLattices S ν).multiple i) * (3 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * κ.backgroundBound)) +
          (27 * Mp * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * κ.backgroundBound)) +
            6 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * κ.backgroundBound)) *
              ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
                (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖)) *
              ((Real.exp (2 * κ.backgroundBound) * (2 * Mp) + Real.exp (2 * κ.backgroundBound) * ((m : ℝ) * A' * (2 / μ))) +
                (((|Mp| + 1) * L * Real.exp κ.backgroundBound + K₁ * Mp) + K₁ * ((m : ℝ) * A' * (2 / μ)))))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ (3 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * κ.backgroundBound)) +
          (27 * Mp * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * κ.backgroundBound)) +
            6 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| * Real.exp (3 * κ.backgroundBound)) *
              ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
                (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖)) *
              ((Real.exp (2 * κ.backgroundBound) * (2 * Mp) + Real.exp (2 * κ.backgroundBound) * ((m : ℝ) * A' * (2 / μ))) +
                (((|Mp| + 1) * L * Real.exp κ.backgroundBound + K₁ * Mp) + K₁ * ((m : ℝ) * A' * (2 / μ)))))) := by
    have hUb0 : 0 ≤ |(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| *
        Real.exp (3 * κ.backgroundBound) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hΘ0 : 0 ≤ (∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
        (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖) :=
      add_nonneg (Finset.sum_nonneg fun t _ => norm_nonneg _) (Finset.sum_nonneg fun t _ => norm_nonneg _)
    have hmA : 0 ≤ (m : ℝ) * A' * (2 / μ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hA0) (by positivity)
    have hCy0 : 0 ≤ (Real.exp (2 * κ.backgroundBound) * (2 * Mp) +
        Real.exp (2 * κ.backgroundBound) * ((m : ℝ) * A' * (2 / μ))) +
        (((|Mp| + 1) * L * Real.exp κ.backgroundBound + K₁ * Mp) + K₁ * ((m : ℝ) * A' * (2 / μ))) := by
      have h1 : 0 ≤ Real.exp (2 * κ.backgroundBound) * (2 * Mp) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      have h2 : 0 ≤ Real.exp (2 * κ.backgroundBound) * ((m : ℝ) * A' * (2 / μ)) :=
        mul_nonneg (Real.exp_pos _).le hmA
      have h3 : 0 ≤ (|Mp| + 1) * L * Real.exp κ.backgroundBound + K₁ * Mp :=
        add_nonneg (mul_nonneg (mul_nonneg (by positivity) hL0) (Real.exp_pos _).le) (mul_nonneg hK0 hMp0)
      have h4 : 0 ≤ K₁ * ((m : ℝ) * A' * (2 / μ)) := mul_nonneg hK0 hmA
      linarith
    have h1 : 0 ≤ 3 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| *
        Real.exp (3 * κ.backgroundBound)) := by positivity
    have h2 : 0 ≤ 27 * Mp * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| *
        Real.exp (3 * κ.backgroundBound)) := mul_nonneg (mul_nonneg (by norm_num) hMp0) hUb0
    have h3 : 0 ≤ 6 * (|(g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ)| *
        Real.exp (3 * κ.backgroundBound)) * ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
          (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖)) *
        ((Real.exp (2 * κ.backgroundBound) * (2 * Mp) +
            Real.exp (2 * κ.backgroundBound) * ((m : ℝ) * A' * (2 / μ))) +
          (((|Mp| + 1) * L * Real.exp κ.backgroundBound + K₁ * Mp) + K₁ * ((m : ℝ) * A' * (2 / μ)))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUb0) hΘ0) hCy0
    linarith
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => (fastPoleLattices S ν).multiple_positive i |>.le) hX0
  -- the threshold: all logarithms at least Cl; all gaps at least c''
  obtain ⟨comps, hcomps⟩ : ∃ l : List (RateExpression m × ℝ), l =
      (List.finRange m).map (fun i => (RateExpression.logarithm i, Cl)) ++
        ((List.product (List.finRange m) (List.finRange m)).filter (fun p => decide (p.1 < p.2))).map
          (fun p => (RateExpression.add (RateExpression.logarithm p.1)
            (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm p.2)), c'')) := ⟨_, rfl⟩
  have hmemL : ∀ i : Fin m, (RateExpression.logarithm i, Cl) ∈ comps := by
    intro i
    rw [hcomps]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have hmemG : ∀ i i' : Fin m, i < i' →
      (RateExpression.add (RateExpression.logarithm i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm i')), c'') ∈ comps := by
    intro i i' hii
    rw [hcomps]
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨(i, i'), List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange i,
      List.mem_finRange i'⟩, by simpa using hii⟩, rfl⟩
  have hchart : ∀ e ∈ comps, ChartComparison e := by
    intro e he
    rw [hcomps] at he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      obtain ⟨_, hplt⟩ := List.mem_filter.mp hp
      exact Or.inr ⟨p.1, p.2, by simpa using hplt, rfl⟩
  refine ⟨Cd, hCd0, ⟨comps⟩, hchart, ?_⟩
  intro T hT i u hu0 hready
  have hLs : Cl ≤ T.path.referenceLog T.path.smallestNode u := hready _ (hmemL T.path.smallestNode)
  have hm' : 0 < m := hm
  obtain ⟨hu_dom, hbox, hbg⟩ := fastPole_real_column hT hm' hu0
  have hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hbox)
  have hbg0 : ∀ l, (fastExtension D).background (T.ordinary.value (u : ℂ)) l = (T.path.referenceBackground u l : ℂ) :=
    fun l => hbg l
  have hB : ∀ l, |T.path.referenceBackground u l| ≤ κ.backgroundBound := by
    intro l
    have h := κ.box_background _ hbox l
    rw [hbg0 l, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hM' : ∀ l, |deriv (fun w : ℝ => T.path.referenceBackground w l) u| ≤ Mp := fun l =>
    (hT.2.2.2.2.1 l u hu0).trans hMleMp
  have hε1 : ∀ l, ‖realJet 1 (fun v => (T.ordinary.real_reference v l : ℂ)) u‖ ≤ |Mp| := fun l =>
    (hT.2.2.2.1 l 1 zero_lt_one (by norm_num) u hu0 hu_dom).trans (hMleMp.trans (le_abs_self Mp))
  have hcolE : ∀ᶠ v : ℝ in nhds u, T.path.start < v ∧ ∀ l,
      (fastExtension D).background (T.ordinary.value (v : ℂ)) l = (T.path.referenceBackground v l : ℂ) := by
    filter_upwards [lt_mem_nhds hu0] with v hv
    have hr := fastPole_real_column hT hm' hv
    exact ⟨lt_of_le_of_lt T.geometry.path_start hv, hr.2.2⟩
  have hΛpos : ∀ x : Fin m, 0 ≤ T.path.rate x u := by
    intro x
    have hroom : (T.geometry.room true ⟨0, hm'⟩).start < u := by
      rw [T.geometry.common_start]
      exact hu0
    have hb := (T.geometry.real_rate_bounds true ⟨0, hm'⟩ x u hroom).1
    have hL1 := T.geometry.reference_positive true ⟨0, hm'⟩ x u hroom
    have hc := T.geometry.constant_positive
    have : 0 ≤ T.path.referenceLog x u / T.geometry.constant := div_nonneg (by linarith) hc.le
    linarith
  have hΛj : 1 ≤ T.path.rate ⟨j.val, j.isLt⟩ u :=
    fastPole_one_le_rate T true ⟨j.val, j.isLt⟩ hu0 (le_trans hClge1 hLs)
  have hgapR : ∀ x y : Fin m, x < y → T.path.referenceLog y u + c'' ≤ T.path.referenceLog x u := by
    intro x y hxy
    have h : c'' ≤ T.path.referenceLog x u + (-1) * T.path.referenceLog y u := hready _ (hmemG x y hxy)
    linarith
  have hgap : ∀ t : Fin P.count, ∀ x : Fin m, fidx t < x →
      T.path.referenceLog x u + c'' ≤ T.path.referenceLog (fidx t) u := fun t x hx => hgapR (fidx t) x hx
  have hsm : ∀ f : Fin m, K₁ * Real.exp (-(μ / 2 * Real.exp (T.path.referenceLog f u))) ≤
      1 / (2 * ((∑ t, ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖) +
        (∑ t, ‖fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1‖) + 1)) := by
    intro f
    rw [← hδdef]
    apply fastPole_small_exp K₁ δ μ _ hK0 hδ0 hμ0
    rw [← hZmin]
    have hlog : Real.log Zmin ≤ T.path.referenceLog f u := le_trans hClZ (hready _ (hmemL f))
    calc Zmin = Real.exp (Real.log Zmin) := (Real.exp_log hZmin0).symm
      _ ≤ Real.exp (T.path.referenceLog f u) := Real.exp_le_exp.mpr hlog
  have hpt := fastPole_point T g κ ν hν j.val j.isLt hjr ((fastPoleLattices S ν).multiple i)
    ((fastPoleLattices S ν).multiple_positive i).le hu0 hu_dom hcolE hbg0 hpu κ.backgroundBound Mp L K₁ μ A' c''
    hμ0 hc''0 hB hM' hε1 hL0 hLc' fidx hfidx hμle hA'bd hsmall hgap hgapR hΛpos hΛj
    (fun t => hK₁pt _ hpu t) hsm
  obtain ⟨hD, hbd⟩ := hpt
  have hjeq : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.eta j j.isLt
  rw [hjeq] at hbd
  refine ⟨hD, ?_⟩
  have hmle : (fastPoleLattices S ν).multiple i ≤ ∑ i' : Fin (fastPoleLattices S ν).count,
      (fastPoleLattices S ν).multiple i' :=
    Finset.single_le_sum (f := fun i' => (fastPoleLattices S ν).multiple i')
      (fun i' _ => ((fastPoleLattices S ν).multiple_positive i').le) (Finset.mem_univ i)
  have hsc0 : 0 ≤ T.path.scale j u := (Real.exp_pos _).le
  have hrate0 : 0 ≤ T.path.rate j u := hΛpos j
  rw [hCd]
  refine le_trans hbd ?_
  apply mul_le_mul_of_nonneg_right _ hrate0
  apply mul_le_mul_of_nonneg_right _ hsc0
  exact mul_le_mul_of_nonneg_right hmle hX0

end Hilbert16.MixedLayers

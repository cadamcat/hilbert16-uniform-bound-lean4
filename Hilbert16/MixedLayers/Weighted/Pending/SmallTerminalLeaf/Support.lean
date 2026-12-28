import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSlotTermAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
noncomputable section


namespace Hilbert16.MixedLayers.SmallTerminalLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem exp_add (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail x + Fin.tail y)) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [ih]
    rfl

/-- A support witness records how many copies of a specified small argument occur. -/
def DegreeSupport {E : FlagChartExtension D} (P : FlagPresentation E) (i : Fin P.count)
    (q : ℕ) (X : FlagArray m n b) : Prop :=
  ∀ ν ∈ Function.support X.coeff, ∃ β : Fin P.count → ℕ,
    P.productExponent β = ν ∧ q ≤ β i

variable {E : FlagChartExtension D} (P : FlagPresentation E)

private theorem productExponent_add (β γ : Fin P.count → ℕ) :
    P.productExponent (β + γ) = P.productExponent β + P.productExponent γ := by
  unfold FlagPresentation.productExponent
  rw [← exp_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Pi.add_apply, Nat.cast_add, add_smul]

private theorem productExponent_zero : P.productExponent 0 = 0 := by
  simp [FlagPresentation.productExponent, exponentOfCoordinates_zero]

private theorem productExponent_single (i : Fin P.count) :
    P.productExponent (Pi.single i 1) = exponentOfCoordinates m (P.exponent i) := by
  simp [FlagPresentation.productExponent, Pi.single_apply, Finset.sum_ite_eq']

theorem degreeSupport_flagEvaluation (i : Fin P.count)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    DegreeSupport P i 0 (P.flagEvaluation f) := by
  classical
  intro ν hν
  by_contra h
  apply hν
  have hz : (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
      P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro β
    rw [if_neg (fun hβ => h ⟨β, hβ, Nat.zero_le _⟩)]
  unfold FlagPresentation.flagEvaluation arrayOfCoeff
  split_ifs <;> simp [hz]

theorem DegreeSupport.mul {i : Fin P.count} {q r : ℕ} {X Y : FlagArray m n b}
    (hX : DegreeSupport P i q X) (hY : DegreeSupport P i r Y) :
    DegreeSupport P i (q + r) (X * Y) := by
  intro ν hν
  obtain ⟨x, hx, y, hy, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset X Y hν
  obtain ⟨β, hβ, hq⟩ := hX x hx
  obtain ⟨γ, hγ, hr⟩ := hY y hy
  refine ⟨β + γ, ?_, Nat.add_le_add hq hr⟩
  rw [productExponent_add, hβ, hγ]

theorem degreeSupport_one (i : Fin P.count) : DegreeSupport P i 0 (1 : FlagArray m n b) := by
  intro ν hν
  have h0 : ν = 0 := by
    by_contra h
    exact hν (by simp [Hilbert16.Retest.CoefficientArray.coeff_one, h])
  exact ⟨0, by simpa [h0] using productExponent_zero P, Nat.zero_le _⟩

theorem DegreeSupport.pow {i : Fin P.count} {q : ℕ} {X : FlagArray m n b}
    (hX : DegreeSupport P i q X) (r : ℕ) : DegreeSupport P i (r * q) (X ^ r) := by
  induction r with
  | zero => simpa using degreeSupport_one P i
  | succ r ih =>
    simpa [pow_succ, Nat.succ_mul] using DegreeSupport.mul P ih hX

theorem degreeSupport_coordinate (i : Fin P.count) :
    DegreeSupport P i 1 (P.flagEvaluation (fun y => y.1 i)) := by
  classical
  rw [P.flagEvaluation_coordinate]
  intro ν hν
  obtain ⟨x, hx, y, hy, hxy⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ hν
  have hx' : x = exponentOfCoordinates m (P.exponent i) := Set.mem_singleton_iff.mp
    (Hilbert16.Retest.CoefficientArray.support_single_subset _ _ hx)
  have hy' : y = 0 := Set.mem_singleton_iff.mp
    (Hilbert16.Retest.CoefficientArray.support_constantHom_subset _ hy)
  refine ⟨Pi.single i 1, ?_, by simp⟩
  rw [productExponent_single]
  simpa [hx', hy'] using hxy

theorem DegreeSupport.list_sum {T : Type*} (L : List T) (f : T → FlagArray m n b)
    {i : Fin P.count} {q : ℕ} (h : ∀ t ∈ L, DegreeSupport P i q (f t)) :
    DegreeSupport P i q ((L.map f).sum) := by
  induction L with
  | nil =>
    intro ν hν
    simp [Retest.CoefficientArray.coeff_zero] at hν
  | cons t L ih =>
    intro ν hν
    simp only [List.map_cons, List.sum_cons] at hν
    rcases Function.support_add (f t).coeff ((L.map f).sum).coeff hν with ht | hL
    · exact h t List.mem_cons_self ν ht
    · exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) ν hL

private theorem sa_of_at (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticAt ℂ f (0, complexify b)) : P.SmallAnalytic f := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  refine ⟨ε, Metric.ball (complexify b) ε, hε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  intro z hz
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hz.1) (Metric.mem_ball.mp hz.2)

private theorem eval_pow (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticAt ℂ f (0, complexify b)) (r : ℕ) :
    P.flagEvaluation (fun y => f y ^ r) = P.flagEvaluation f ^ r := by
  induction r with
  | zero =>
    simp only [pow_zero]
    have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ => (1 : ℂ))
      isOpen_univ (Set.mem_univ _) analyticOnNhd_const
    rw [h]
    unfold flagConstant ordinaryGermAt
    rw [dif_pos analyticAt_const]
    exact map_one _
  | succ r ih =>
    simp only [pow_succ]
    rw [P.flagEvaluation_mul (f := fun y => f y ^ r) (g := f)
      (sa_of_at P (hf.fun_pow r)) (sa_of_at P hf), ih]

private theorem coord_at {N : ℕ} (i : Fin N) (y : (Fin N → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun z : (Fin N → ℂ) × ComplexSpace n => z.1 i) y :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin N → ℂ) (ComplexSpace n))).analyticAt y

variable {A : PrimitiveFlagMap (.mixed S C) D}

private def inverseRegular (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t) /
    ((fastPoleRatio g E).unit y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t))

private theorem inverseRegular_at (g : MixedUnbalancedGeometry A 0)
    (hb : complexify b ∈ (fastChartData A).ordinaryDomain) :
    AnalyticAt ℂ (inverseRegular g (fastExtension D)) (0, complexify b) := by
  let E := fastExtension D
  let y₀ : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n := (0, complexify b)
  have hE : complexify b ∈ E.domain := hb.1.1.1
  have hu : AnalyticAt ℂ (g.ratioUnit E) (complexify b) := by
    exact analyticAt_const.mul
      (((E.background_analytic _ _ hE).sub (E.background_analytic _ _ hE)).sub
        (E.background_analytic _ _ hE)).cexp
  have haff : ∀ c : Fin 2, AnalyticAt ℂ (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + smallTheta g c y.1) y₀ := by
    intro c
    exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun t _ =>
      analyticAt_const.mul (coord_at t y₀))
  have hunit : g.ratioUnit E (complexify b) ≠ 0 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr
      (div_ne_zero (g.leading_pos 0).ne' (g.leading_pos (otherMixedClock 0)).ne')
  have hne : g.ratioUnit E y₀.2 * (1 + smallTheta g 0 y₀.1) ≠ 0 := by
    simpa [y₀, smallTheta] using hunit
  have hu' : AnalyticAt ℂ
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => g.ratioUnit E y.2) y₀ :=
    AnalyticAt.comp (x := y₀) (f := fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => y.2)
      hu analyticAt_snd
  have h := (haff (otherMixedClock 0)).div (hu'.mul (haff 0)) hne
  exact h

private theorem degreeSupport_inverse (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν)
    (hb : complexify b ∈ (fastChartData A).ordinaryDomain) :
    DegreeSupport (smallBasePres g (fastChartData A) ν hν)
      (fastPoleRatio g (fastExtension D)).inverseSlot 1
      ((smallBasePres g (fastChartData A) ν hν).flagEvaluation (smallInverseRatio g (fastExtension D))) := by
  let P := smallBasePres g (fastChartData A) ν hν
  let i := (fastPoleRatio g (fastExtension D)).inverseSlot
  have heq : smallInverseRatio g (fastExtension D) =
      fun y => y.1 i * inverseRegular g (fastExtension D) y := by
    funext y
    unfold smallInverseRatio inverseRegular
    ring
  have hev : P.flagEvaluation (smallInverseRatio g (fastExtension D)) =
      P.flagEvaluation (fun y => y.1 i) * P.flagEvaluation (inverseRegular g (fastExtension D)) := by
    calc
      _ = P.flagEvaluation (fun y => y.1 i * inverseRegular g (fastExtension D) y) :=
        congrArg P.flagEvaluation heq
      _ = _ := P.flagEvaluation_mul (sa_of_at P (coord_at i _))
        (sa_of_at P (inverseRegular_at g hb))
  have hd : DegreeSupport P i 1
      (P.flagEvaluation (fun y => y.1 i) * P.flagEvaluation (inverseRegular g (fastExtension D))) := by
    simpa using DegreeSupport.mul P (degreeSupport_coordinate P i)
      (degreeSupport_flagEvaluation P i (inverseRegular g (fastExtension D)))
  exact Eq.mpr (congrArg (fun X => DegreeSupport P i 1 X) hev) hd

/-- The inverse-ratio power in a slot term gives the same lower bound on its support witnesses. -/
theorem degreeSupport_slotTerm (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν)
    {O : Set (MixedCoefficientPoint S)}
    (hb : complexify b ∈ (fastChartData A).ordinaryDomain)
    (hbO : fastCoefficientPoint (fastChartData A) (complexify b) ∈ O)
    (charge : Bool) (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers)
    (hc : AnalyticOnNhd ℂ s.1 O) :
    DegreeSupport (smallBasePres g (fastChartData A) ν hν)
      (fastPoleRatio g (fastExtension D)).inverseSlot s.2.ratio
      ((smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => smallSlotTerm g (fastExtension D) charge s (y, fastCoefficientPoint (fastChartData A) y.2))) := by
  let P := smallBasePres g (fastChartData A) ν hν
  let t : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers := (s.1, {s.2 with ratio := 0})
  have htheta : ∀ c, 1 + smallTheta g c (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) ≠ 0 := by
    intro c
    have hz : smallTheta g c (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      change _ * (0 : ℂ) = 0
      exact mul_zero _
    rw [hz]
    norm_num
  have ht : AnalyticAt ℂ (fun y => smallSlotTerm g (fastExtension D) charge t
      (y, fastCoefficientPoint (fastChartData A) y.2)) (0, complexify b) :=
    smallSlotTerm_analyticOnNhd g charge t hc _ ⟨hb, hbO, htheta 0, htheta 1⟩
  have hh : AnalyticAt ℂ (smallInverseRatio g (fastExtension D)) (0, complexify b) := by
    have heq : smallInverseRatio g (fastExtension D) = fun y =>
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot * inverseRegular g (fastExtension D) y := by
      funext y
      unfold smallInverseRatio inverseRegular
      ring
    rw [heq]
    exact (coord_at _ _).mul (inverseRegular_at g hb)
  have heq : (fun y => smallSlotTerm g (fastExtension D) charge s
        (y, fastCoefficientPoint (fastChartData A) y.2)) =
      fun y => smallSlotTerm g (fastExtension D) charge t
        (y, fastCoefficientPoint (fastChartData A) y.2) * smallInverseRatio g (fastExtension D) y ^ s.2.ratio := by
    funext y
    simp only [smallSlotTerm, t, pow_zero, mul_one]
    ring
  let i := (fastPoleRatio g (fastExtension D)).inverseSlot
  let f : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun y =>
    smallSlotTerm g (fastExtension D) charge t (y, fastCoefficientPoint (fastChartData A) y.2)
  have hev : P.flagEvaluation (fun y => smallSlotTerm g (fastExtension D) charge s
        (y, fastCoefficientPoint (fastChartData A) y.2)) =
      P.flagEvaluation f * P.flagEvaluation (smallInverseRatio g (fastExtension D)) ^ s.2.ratio := by
    calc
      _ = P.flagEvaluation (fun y => f y * smallInverseRatio g (fastExtension D) y ^ s.2.ratio) :=
        congrArg P.flagEvaluation heq
      _ = P.flagEvaluation f * P.flagEvaluation (fun y => smallInverseRatio g (fastExtension D) y ^ s.2.ratio) :=
        P.flagEvaluation_mul (sa_of_at P ht) (sa_of_at P (hh.fun_pow _))
      _ = _ := congrArg (fun X => P.flagEvaluation f * X) (eval_pow P hh s.2.ratio)
  have hd : DegreeSupport P i s.2.ratio
      (P.flagEvaluation f * P.flagEvaluation (smallInverseRatio g (fastExtension D)) ^ s.2.ratio) := by
    simpa using DegreeSupport.mul P (degreeSupport_flagEvaluation P i f)
      (DegreeSupport.pow P (degreeSupport_inverse g ν hν hb) s.2.ratio)
  exact Eq.mpr (congrArg (fun X => DegreeSupport P i s.2.ratio X) hev) hd

/-- Taking a word jet of slot terms preserves their inverse-ratio power. -/
theorem slotJet_ratio (ω χ σω : ℝ) (charge : Bool) (word : List (Fin a))
    (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers) :
    ∀ t ∈ termListJet C (smallSlotStep ω χ σω charge) word [s], t.2.ratio = s.2.ratio := by
  induction word with
  | nil =>
    intro t ht
    have h : t = s := by simpa only [termListJet, List.mem_singleton] using ht
    exact congrArg (fun u : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers => u.2.ratio) h
  | cons j word ih =>
    intro t ht
    simp only [termListJet, List.mem_flatMap] at ht
    obtain ⟨u, hu, ht⟩ := ht
    have hu' := ih u hu
    simp only [smallSlotStep, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hu'

/-- Word differentiation of a slot term keeps its original inverse-ratio support bound. -/
theorem degreeSupport_slotJet (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (word : List (Fin a))
    (charge : Bool) (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers)
    (hc : AnalyticOnNhd ℂ s.1 (smallSeriesCoefficientRoom G)) :
    DegreeSupport (smallBasePres g (fastChartData A) ν hν)
      (fastPoleRatio g (fastExtension D)).inverseSlot s.2.ratio
      ((smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => mixedOutputJet C (fun v => smallSlotTerm g (fastExtension D) charge s
          (smallShiftAction g ν v (y, fastCoefficientPoint (fastChartData A) y.2))) word 0)) := by
  let P := smallBasePres g (fastChartData A) ν hν
  let O := smallSeriesCoefficientRoom G
  let step := smallSlotStep (S := S) (smallOmega S : ℝ) (fastChargeWeight ν)
    ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) charge
  let L := termListJet C step word [s]
  obtain ⟨hbox, hb, hdom, hO⟩ := smallBox_props g κ
  have hs : SmallSlotAdmissible O s.2.shift (s.2.clock + s.2.lead) s := ⟨hc, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨hadm, hjet⟩ := smallSlot_actionJet_eq g (fastExtension D) ν charge
    (isOpen_smallSeriesCoefficientRoom G) s.2.shift _ s hs word
  have hθ : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) κ.slot ×ˢ κ.box,
      1 + smallTheta g 0 y.1 ≠ 0 ∧ 1 + smallTheta g 1 y.1 ≠ 0 := by
    intro y hy
    have hz : ∀ t, ‖y.1 t‖ < 2 * κ.slot := fun t =>
      (lt_of_le_of_lt (norm_le_pi_norm y.1 t) (by simpa using hy.1)).trans
        (by linarith [κ.slot_pos])
    exact ⟨small_one_add_theta_ne g κ 0 _ hz, small_one_add_theta_ne g κ 1 _ hz⟩
  have heq : P.flagEvaluation
      (fun y => mixedOutputJet C (fun v => smallSlotTerm g (fastExtension D) charge s
        (smallShiftAction g ν v (y, fastCoefficientPoint (fastChartData A) y.2))) word 0) =
      P.flagEvaluation (fun y => (L.map fun t => smallSlotTerm g (fastExtension D) charge t
        (y, fastCoefficientPoint (fastChartData A) y.2)).sum) := by
    apply flagEvaluation_congr_ball P κ.slot_pos hbox hb
    intro y hy
    rw [mixedOutputJet_action_eq C (smallShiftAction g ν) (smallShiftAction_add g ν), smallShiftAction_zero]
    exact hjet _ ⟨hO _ hy.2, (hθ y hy).1, (hθ y hy).2⟩
  rw [heq, flagEvaluation_list_sum P L _ κ.slot_pos hbox hb (fun t ht y hy =>
    smallSlotTerm_analyticOnNhd g charge t (hadm t ht).1 y
      ⟨hdom hy.2, hO _ hy.2, (hθ y hy).1, (hθ y hy).2⟩)]
  apply DegreeSupport.list_sum P L
  intro t ht
  have hr : t.2.ratio = s.2.ratio := slotJet_ratio _ _ _ charge word s t ht
  rw [← hr]
  exact degreeSupport_slotTerm g ν hν (hdom hb) (hO _ hb) charge t (hadm t ht).1

/-- At the terminal band a product exponent specifies a matching multi-index. -/
theorem matches_of_productExponent (β : Fin P.count → ℕ) (e : Space m)
    (hP : ∀ t, P.Early m t) (hβ : P.productExponent β = exponentOfCoordinates m e) :
    P.Matches m le_rfl e β := by
  refine ⟨fun t ht => False.elim (ht (hP t)), ?_⟩
  intro l
  have h := congrArg (fun ν => exponentCoordinates m ν l) hβ
  simpa [FlagPresentation.productExponent, exponentCoordinates_ofCoordinates, Finset.sum_apply] using h

end Hilbert16.MixedLayers.SmallTerminalLeaf

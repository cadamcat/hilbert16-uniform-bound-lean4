import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastFormalFamily
import Hilbert16.MixedLayers.Pending.FastRecipeIndexSupport
import Hilbert16.MixedLayers.Pending.FastRecipeJetEnvelope
import Hilbert16.MixedLayers.Pending.FastRecipeJetSummable
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Pending.SmallRecipeSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.FastSlotForm
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.ClassEvalEquiv
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.ClassStepEquiv
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastChargeMultiple
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastCoefficientAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastInvWEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastRecipeSeriesSum
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastShiftAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastShiftRegion
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastSlotStepClasses
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastSlotTermAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastSlotTermEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastSlotTermShift
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FlagEvaluationTsum
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.MonomialClassArray
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.OutputJetHasSum
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.RecipeJetTermEq
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.RecipePieceClasses
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSeparatedAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSeriesSum
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallShiftAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallShiftRegion
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSlotStepClasses
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSlotTermAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSlotTermEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallSlotTermShift
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallSlotForm
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Flag evaluations of word jets of recipe series

The word jet of a presentation value along the shift action is the iterated derivative along the action; on a series
of slot terms it is computed term by term by the shift rules of the slots. Both the flag evaluation of the jet of a
slot term and the sum of the terms of the recipe jet of the matching recipe term are the flag value of the class jet
of one term. Source: `08-mixed.tex:1130–1135,1166–1183,1366–1408`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Jets along an additive shift action -/

/-- The word jet of `v ↦ G (Ψ v x)` at a shift `u` is the jet along the action at `Ψ u x`, for an additive action. -/
theorem mixedOutputJet_action_eq {X : Type*} (C : MixedCertificate K S)
    (Ψ : (ℂ × ℂ) × MixedCoefficientPoint S → X → X) (hΨ : ∀ u v x, Ψ v (Ψ u x) = Ψ (v + u) x)
    (G : X → ℂ) (x : X) (w : List (Fin a)) (u : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedOutputJet C (fun v => G (Ψ v x)) w u = actionJet C Ψ G w (Ψ u x) := by
  induction w generalizing u with
  | nil => rfl
  | cons j w ih =>
    have h1 : mixedOutputJet C (fun v => G (Ψ v x)) w = fun u' => actionJet C Ψ G w (Ψ u' x) := funext ih
    have h2 : (fun v => actionJet C Ψ G w (Ψ v (Ψ u x))) = fun v => actionJet C Ψ G w (Ψ (v + u) x) := by
      funext v
      rw [hΨ]
    show fderiv ℂ (mixedOutputJet C (fun v => G (Ψ v x)) w) u _ =
      fderiv ℂ (fun v => actionJet C Ψ G w (Ψ v (Ψ u x))) 0 _
    have h3 := fderiv_comp_add_right (𝕜 := ℂ) (f := fun y => actionJet C Ψ G w (Ψ y x)) (x := 0) u
    rw [zero_add] at h3
    rw [h1, h2, h3]

/-- Derivative of a finite list sum of functions differentiable at a point. -/
theorem hasFDerivAt_list_sum {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : List T)
    (f : T → E → ℂ) (f' : T → E →L[ℂ] ℂ) (x : E) (hf : ∀ s ∈ L, HasFDerivAt (f s) (f' s) x) :
    HasFDerivAt (fun v => (L.map fun s => f s v).sum) (L.map f').sum x := by
  induction L with
  | nil => simpa using hasFDerivAt_const (0 : ℂ) x
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf s List.mem_cons_self).add (ih fun s' hs' => hf s' (List.mem_cons_of_mem _ hs'))

theorem list_sum_clm_apply {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : List T)
    (f' : T → E →L[ℂ] ℂ) (d : E) : (L.map f').sum d = (L.map fun s => f' s d).sum := by
  induction L with
  | nil => simp
  | cons s L ih => simp [ih]

theorem termListFun_flatMap {T X : Type*} (ev : T → X → ℂ) (L : List T) (f : T → List T) (x : X) :
    termListFun ev (L.flatMap f) x = (L.map fun s => termListFun ev (f s) x).sum := by
  induction L with
  | nil => simp [termListFun]
  | cons s L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp [termListFun, List.map_append, List.sum_append]

/-- **Jets of term lists along a shift action.** If on an open set every admissible term has, along the action, the
derivative of its shift step, and steps keep admissibility, then the jet along a word of a list of admissible terms is
the list of its iterated steps. -/
theorem actionJet_termListFun {X T : Type*} [TopologicalSpace X] (C : MixedCertificate K S)
    (Ψ : (ℂ × ℂ) × MixedCoefficientPoint S → X → X) (ev : T → X → ℂ)
    (step : (ℂ × ℂ) × MixedCoefficientPoint S → T → List T) {U : Set X} (hU : IsOpen U)
    (hΨc : ∀ x ∈ U, ContinuousAt (fun v => Ψ v x) 0) (hΨ0 : ∀ x, Ψ 0 x = x) (P : T → Prop)
    (hstep : ∀ s, P s → ∀ x ∈ U, ∀ d, DifferentiableAt ℂ (fun v => ev s (Ψ v x)) 0 ∧
      fderiv ℂ (fun v => ev s (Ψ v x)) 0 d = termListFun ev (step d s) x)
    (hP : ∀ s, P s → ∀ d, ∀ s' ∈ step d s, P s') (w : List (Fin a)) (L : List T) (hL : ∀ s ∈ L, P s) :
    (∀ s ∈ termListJet C step w L, P s) ∧
      ∀ x ∈ U, actionJet C Ψ (termListFun ev L) w x = termListFun ev (termListJet C step w L) x := by
  induction w with
  | nil => exact ⟨hL, fun x _ => rfl⟩
  | cons j w ih =>
    obtain ⟨hPw, hw⟩ := ih
    set dj := mixedDirection (C.layout (Pi.single j 1))
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [termListJet, List.mem_flatMap] at hs
      obtain ⟨s₀, hs₀, hs⟩ := hs
      exact hP s₀ (hPw s₀ hs₀) _ s hs
    · intro x hx
      have hev : (fun v => actionJet C Ψ (termListFun ev L) w (Ψ v x)) =ᶠ[𝓝 0]
          fun v => termListFun ev (termListJet C step w L) (Ψ v x) := by
        have hmem : ∀ᶠ v in 𝓝 (0 : (ℂ × ℂ) × MixedCoefficientPoint S), Ψ v x ∈ U :=
          (hΨc x hx).preimage_mem_nhds (by rw [hΨ0]; exact hU.mem_nhds hx)
        filter_upwards [hmem] with v hv
        exact hw _ hv
      show fderiv ℂ (fun v => actionJet C Ψ (termListFun ev L) w (Ψ v x)) 0 dj = _
      rw [hev.fderiv_eq]
      have hder : HasFDerivAt (fun v => termListFun ev (termListJet C step w L) (Ψ v x))
          ((termListJet C step w L).map fun s => fderiv ℂ (fun v => ev s (Ψ v x)) 0).sum 0 :=
        hasFDerivAt_list_sum _ (fun s v => ev s (Ψ v x)) _ 0 fun s hs =>
          ((hstep s (hPw s hs) x hx dj).1).hasFDerivAt
      rw [hder.fderiv, list_sum_clm_apply]
      show _ = termListFun ev ((termListJet C step w L).flatMap (step dj)) x
      rw [termListFun_flatMap]
      congr 1
      refine List.map_congr_left fun s hs => ?_
      exact (hstep s (hPw s hs) x hx dj).2

/-! ### The fast shift action -/

variable {A : PrimitiveFlagMap (.mixed S C) D}

theorem fastSlotShift_add (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g ω ν v (fastSlotShift g ω ν u z) = fastSlotShift g ω ν (v + u) z := by
  have hclock : ∀ c, fastClockShift (v + u) c = fastClockShift v c + fastClockShift u c := by
    intro c
    unfold fastClockShift
    split_ifs <;> rfl
  have hD : fastSlotAt g (fastSlotShift g ω ν u z) .shift trivial =
      fastSlotAt g z .shift trivial * Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock 1)) := by
    show fastSlotShift g ω ν u z (fastSlotEquiv g ⟨.shift, trivial⟩) = _
    unfold fastSlotShift
    rw [show ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩)).1 = .shift from
      congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply _)]
    rfl
  have hlead : ∀ c, fastSlotAt g (fastSlotShift g ω ν u z) (.leadInverse c) trivial =
      fastSlotAt g z (.leadInverse c) trivial := by
    intro c
    show fastSlotShift g ω ν u z (fastSlotEquiv g ⟨.leadInverse c, trivial⟩) = _
    unfold fastSlotShift
    rw [show ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨.leadInverse c, trivial⟩)).1 = .leadInverse c from
      congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply _)]
    rfl
  funext t
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
    simp only [fastSlotShift, hs, hclock]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  | shift =>
    simp only [fastSlotShift, hs, hclock]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  | shiftNode l =>
    simp only [fastSlotShift, hs, hclock]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  | shiftOrdinary =>
    have e1 : fastSlotShift g ω ν v (fastSlotShift g ω ν u z) t =
        (fastSlotShift g ω ν u z t + fastClockShift v (otherMixedClock 1) *
          fastSlotAt g (fastSlotShift g ω ν u z) .shift trivial) *
          Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock 1)) := by
      unfold fastSlotShift; rw [hs]
    have e2 : fastSlotShift g ω ν u z t = (z t + fastClockShift u (otherMixedClock 1) *
          fastSlotAt g z .shift trivial) * Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock 1)) := by
      unfold fastSlotShift; rw [hs]
    have e3 : fastSlotShift g ω ν (v + u) z t = (z t + fastClockShift (v + u) (otherMixedClock 1) *
          fastSlotAt g z .shift trivial) * Complex.exp (-(ω : ℂ) * fastClockShift (v + u) (otherMixedClock 1)) := by
      unfold fastSlotShift; rw [hs]
    rw [e1, e2, e3, hD, hclock,
      show -(ω : ℂ) * (fastClockShift v (otherMixedClock 1) + fastClockShift u (otherMixedClock 1)) =
        -(ω : ℂ) * fastClockShift u (otherMixedClock 1) + -(ω : ℂ) * fastClockShift v (otherMixedClock 1) by ring,
      Complex.exp_add]
    ring
  | inverse => simp only [fastSlotShift, hs]
  | thetaNode c l => simp only [fastSlotShift, hs]
  | thetaOrdinary c =>
    have e1 : fastSlotShift g ω ν v (fastSlotShift g ω ν u z) t =
        fastSlotShift g ω ν u z t + fastClockShift v c * fastSlotAt g (fastSlotShift g ω ν u z) (.leadInverse c) trivial := by
      unfold fastSlotShift; rw [hs]
    have e2 : fastSlotShift g ω ν u z t = z t + fastClockShift u c * fastSlotAt g z (.leadInverse c) trivial := by
      unfold fastSlotShift; rw [hs]
    have e3 : fastSlotShift g ω ν (v + u) z t = z t + fastClockShift (v + u) c * fastSlotAt g z (.leadInverse c) trivial := by
      unfold fastSlotShift; rw [hs]
    rw [e1, e2, e3, hlead, hclock]
    ring
  | leadInverse c => simp only [fastSlotShift, hs]

/-! ### Class sums of lists -/

theorem list_range_map_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem finset_sum_range_mul_eleven {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ q ∈ Finset.range (N * 11), f q = ∑ q ∈ Finset.range N, ∑ k ∈ Finset.range 11, f (11 * q + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (N + 1) * 11 = N * 11 + 11 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun q => ∑ k ∈ Finset.range 11, f (11 * q + k)) N, mul_comm N 11]

theorem clockClassSum_flatMap {T : Type*} (L : List T) (f : T → ClockClassList S) (κ : ℤ × ℤ)
    (pt : MixedCoefficientPoint S) :
    clockClassSum (L.flatMap f) κ pt = (L.map fun s => clockClassSum (f s) κ pt).sum := by
  induction L with
  | nil => simp [clockClassSum]
  | cons s L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp [clockClassSum, List.map_append, List.sum_append]

theorem clockClassSum_map_range (N : ℕ) (f : ℕ → (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ)) (κ : ℤ × ℤ)
    (pt : MixedCoefficientPoint S) :
    clockClassSum ((List.range N).map f) κ pt = ∑ q ∈ Finset.range N, if (f q).2 = κ then (f q).1 pt else 0 := by
  unfold clockClassSum
  rw [List.map_map]
  exact list_range_map_sum N _

/-- Equivalence is transitive. -/
theorem ClockClassEquiv.trans {O : Set (MixedCoefficientPoint S)} {L₁ L₂ L₃ : ClockClassList S}
    (h₁ : ClockClassEquiv O L₁ L₂) (h₂ : ClockClassEquiv O L₂ L₃) : ClockClassEquiv O L₁ L₃ :=
  fun κ pt hpt => (h₁ κ pt hpt).trans (h₂ κ pt hpt)

/-- Term-by-term equivalence of the images of a list under two maps gives equivalent flatMaps. -/
theorem ClockClassEquiv.flatMap {T : Type*} {O : Set (MixedCoefficientPoint S)} (L : List T)
    (f₁ f₂ : T → ClockClassList S) (h : ∀ s ∈ L, ClockClassEquiv O (f₁ s) (f₂ s)) :
    ClockClassEquiv O (L.flatMap f₁) (L.flatMap f₂) := by
  intro κ pt hpt
  rw [clockClassSum_flatMap, clockClassSum_flatMap]
  congr 1
  exact List.map_congr_left fun s hs => h s hs κ pt hpt

theorem clockClassJet_analytic (C : MixedCertificate K S) (ρ : ℝ × ℝ) {O : Set (MixedCoefficientPoint S)}
    (hO : IsOpen O) (w : List (Fin a)) {L : ClockClassList S} (hL : ClockClassAnalytic O L) :
    ClockClassAnalytic O (clockClassJet C ρ w L) := by
  induction w with
  | nil => exact hL
  | cons j w ih => exact (clockClassStep_flatMap_equiv ρ _ hO ih ih (fun _ _ _ => rfl)).1

theorem clockClassJet_equiv (C : MixedCertificate K S) (ρ : ℝ × ℝ) {O : Set (MixedCoefficientPoint S)}
    (hO : IsOpen O) (w : List (Fin a)) {L₁ L₂ : ClockClassList S} (h₁ : ClockClassAnalytic O L₁)
    (h₂ : ClockClassAnalytic O L₂) (h : ClockClassEquiv O L₁ L₂) :
    ClockClassEquiv O (clockClassJet C ρ w L₁) (clockClassJet C ρ w L₂) := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    exact (clockClassStep_flatMap_equiv ρ _ hO (clockClassJet_analytic C ρ hO w h₁)
      (clockClassJet_analytic C ρ hO w h₂) ih).2

/-! ### The recipe side -/

theorem recipeJetTerm_props (C : MixedCertificate K S) (ρ : ℝ × ℝ) {O : Set (MixedCoefficientPoint S)}
    (hO : IsOpen O) (w : List (Fin a)) (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial)
    (hs : AnalyticOnNhd ℂ s.1 O) (hslope : s.2.slope = 0) (hrate : s.2.rate 0 = ρ.1 ∧ s.2.rate 1 = ρ.2) (q : ℕ) :
    AnalyticOnNhd ℂ (recipeJetTerm C w s q).1 O ∧ (recipeJetTerm C w s q).2.slope = 0 ∧
      (recipeJetTerm C w s q).2.rate 0 = ρ.1 ∧ (recipeJetTerm C w s q).2.rate 1 = ρ.2 := by
  induction w generalizing q with
  | nil => exact ⟨hs, hslope, hrate⟩
  | cons j w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (q / 11)
    exact (recipeJetPiece_classes_equiv (C.layout (Pi.single j 1)) ρ hO _ h1 h2 ⟨h3, h4⟩).1 (q % 11)

theorem recipeJetClassList_equiv (C : MixedCertificate K S) (ρ : ℝ × ℝ) {O : Set (MixedCoefficientPoint S)}
    (hO : IsOpen O) (w : List (Fin a)) (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial)
    (hs : AnalyticOnNhd ℂ s.1 O) (hslope : s.2.slope = 0) (hrate : s.2.rate 0 = ρ.1 ∧ s.2.rate 1 = ρ.2) :
    ClockClassAnalytic O (recipeJetClassList C w s) ∧
      ClockClassEquiv O (recipeJetClassList C w s) (clockClassJet C ρ w [(s.1, mixedMonomialClass s.2)]) := by
  have hprops := recipeJetTerm_props C ρ hO w s hs hslope hrate
  refine ⟨?_, ?_⟩
  · intro s' hs'
    simp only [recipeJetClassList, List.mem_map, List.mem_range] at hs'
    obtain ⟨q, -, rfl⟩ := hs'
    exact (hprops q).1
  induction w with
  | nil =>
    intro κ pt hpt
    simp [recipeJetClassList, recipeJetTerm, clockClassSum, clockClassJet]
  | cons j w ih =>
    have hpropsw := recipeJetTerm_props C ρ hO w s hs hslope hrate
    have ihw := ih hpropsw
    set v := C.layout (Pi.single j 1)
    -- the jet list along `j :: w` is the flatMap of the eleven pieces of the jet list along `w`
    have hstep : ClockClassEquiv O (recipeJetClassList C (j :: w) s)
        ((recipeJetClassList C w s).flatMap (clockClassStep ρ (mixedDirection v))) := by
      intro κ pt hpt
      rw [clockClassSum_flatMap]
      unfold recipeJetClassList
      rw [clockClassSum_map_range, List.map_map, list_range_map_sum, List.length_cons, pow_succ,
        finset_sum_range_mul_eleven]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hpropsw q
      have hpc := (recipeJetPiece_classes_equiv v ρ hO (recipeJetTerm C w s q) h1 h2 ⟨h3, h4⟩).2 κ pt hpt
      rw [clockClassSum_map_range] at hpc
      simp only [Function.comp_apply]
      rw [← hpc]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < 11 := Finset.mem_range.mp hk
      have hdiv : (11 * q + k) / 11 = q := by omega
      have hmod : (11 * q + k) % 11 = k := by omega
      simp only [recipeJetTerm, hdiv, hmod]
      rfl
    refine hstep.trans ?_
    have hanw : ClockClassAnalytic O (recipeJetClassList C w s) := by
      intro s' hs'
      simp only [recipeJetClassList, List.mem_map, List.mem_range] at hs'
      obtain ⟨q, -, rfl⟩ := hs'
      exact (hpropsw q).1
    exact (clockClassStep_flatMap_equiv ρ _ hO hanw
      (clockClassJet_analytic C ρ hO w (by
        intro s' hs'
        simp only [List.mem_singleton] at hs'
        subst hs'
        exact hs)) ihw).2

theorem flagConstant_congr_of_eventuallyEq {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[𝓝 b] g₂) :
    flagConstant (b := b) m g₁ = flagConstant (b := b) m g₂ := by
  classical
  have hg : ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
    unfold ordinaryGermAt
    by_cases h₁ : AnalyticAt ℝ g₁ b
    · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
      rw [dif_pos h₁, dif_pos h₂]
      exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
    · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
      rw [dif_neg h₁, dif_neg h₂]
  unfold flagConstant
  rw [hg]

/-- **Recipe side.** The terms `11 ^ |w| N + q` of the jet of a recipe along a word, for a term `N` of slope `0` whose
coefficient is a holomorphic function of the coefficient point, sum to the flag value of the class jet of that term. -/
theorem recipeJet_terms_eq_classEval (A : PrimitiveFlagMap (.mixed S C) D) (R : MixedTerminalRecipe a)
    (sign : Bool) (N : ℕ) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) (c : MixedCoefficientPoint S → ℂ)
    (hc : AnalyticOnNhd ℂ c O)
    (hcoef : ∀ (xb : Space a) (oL oW : ℝ), mixedKernelPoint C xb ∈ O →
      R.coefficient sign N xb oL oW = c (mixedKernelPoint C xb))
    (hslope : (R.monomial sign N).slope = 0) (hL : IsUnit (formalClock D (A.clockExpression 0)))
    (hW : IsUnit (formalClock D (A.clockExpression 1))) (hφ : ContinuousAt (mixedBoundedPoint A) b)
    (hφb : mixedBoundedPoint A b ∈ O)
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
      AnalyticAt ℝ (fun t => f (mixedBoundedPoint A t)) b) (w : List (Fin a)) :
    ∑ q ∈ Finset.range (11 ^ w.length), mixedTerm (mixedRecipeJet C.layout w R) A sign (11 ^ w.length * N + q) =
      clockClassEval A (mixedBoundedPoint A) ((R.monomial sign N).rate 0, (R.monomial sign N).rate 1)
        (clockClassJet C ((R.monomial sign N).rate 0, (R.monomial sign N).rate 1) w
          [(c, mixedMonomialClass (R.monomial sign N))]) := by
  set ρ : ℝ × ℝ := ((R.monomial sign N).rate 0, (R.monomial sign N).rate 1) with hρ
  have hprops := recipeJetTerm_props C ρ hO w (c, R.monomial sign N) hc hslope ⟨rfl, rfl⟩
  have hnear : ∀ᶠ t in 𝓝 b, mixedBoundedPoint A t ∈ O := hφ.preimage_mem_nhds (hO.mem_nhds hφb)
  have hterm : ∀ q ∈ Finset.range (11 ^ w.length),
      mixedTerm (mixedRecipeJet C.layout w R) A sign (11 ^ w.length * N + q) =
        flagConstant m (fun t => (recipeJetTerm C w (c, R.monomial sign N) q).1 (mixedBoundedPoint A t)) *
          clockClassArray A ρ (mixedMonomialClass (recipeJetTerm C w (c, R.monomial sign N) q).2) := by
    intro q hq
    obtain ⟨hmon, -, hco⟩ :=
      mixedRecipeJet_term_eq C R sign N hO c hc hcoef w q (Finset.mem_range.mp hq)
    obtain ⟨-, hsl, hr0, hr1⟩ := hprops q
    unfold mixedTerm
    rw [hmon, mixedMonomialArray_eq_clockClassArray A _ hsl hL hW, hr0, hr1]
    congr 1
    apply flagConstant_congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    exact hco _ _ _ ht
  rw [Finset.sum_congr rfl hterm]
  have hlist : clockClassEval A (mixedBoundedPoint A) ρ (recipeJetClassList C w (c, R.monomial sign N)) =
      ∑ q ∈ Finset.range (11 ^ w.length),
        flagConstant m (fun t => (recipeJetTerm C w (c, R.monomial sign N) q).1 (mixedBoundedPoint A t)) *
          clockClassArray A ρ (mixedMonomialClass (recipeJetTerm C w (c, R.monomial sign N) q).2) := by
    unfold clockClassEval recipeJetClassList
    rw [List.map_map]
    exact list_range_map_sum _ _
  rw [← hlist]
  obtain ⟨han, heq⟩ := recipeJetClassList_equiv C ρ hO w (c, R.monomial sign N) hc hslope ⟨rfl, rfl⟩
  exact clockClassEval_equiv A ρ hO hφ hφb hφa han
    (clockClassJet_analytic C ρ hO w (by
      intro s' hs'
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact hc)) heq

/-! ### Flag evaluations: locality and finite sums -/

section FlagEvalAux

variable {C' : RealFlagCoordinates F n b} {E' : FlagChartExtension C'}

theorem flagEvaluation_congr_ball (P : FlagPresentation E')
    {F₁ F₂ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} {ρ : ℝ} {V : Set (ComplexSpace n)}
    (hρ : 0 < ρ) (hV : IsOpen V) (hb : complexify b ∈ V)
    (hF : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, F₁ y = F₂ y) :
    P.flagEvaluation F₁ = P.flagEvaluation F₂ := by
  classical
  have hgerm : ∀ β, P.smallCoeffGerm F₁ β = P.smallCoeffGerm F₂ β := by
    intro β
    unfold FlagPresentation.smallCoeffGerm ordinaryGermAt
    have hcont : Continuous (complexify : Space n → ComplexSpace n) := by
      unfold complexify
      fun_prop
    have hev : ∀ᶠ t in 𝓝 b, complexify t ∈ V := hcont.continuousAt.eventually_mem (hV.mem_nhds hb)
    have hU : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
    have heq : (fun t => smallTaylorCoeff F₁ (0, complexify t) β) =ᶠ[𝓝 b]
        fun t => smallTaylorCoeff F₂ (0, complexify t) β := by
      filter_upwards [hev] with t ht
      have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V :=
        Set.mk_mem_prod (Metric.mem_ball_self hρ) ht
      have hF' : F₁ =ᶠ[𝓝 ((0 : Fin P.count → ℂ), complexify t)] F₂ :=
        Filter.eventually_of_mem (hU.mem_nhds hmem) hF
      unfold smallTaylorCoeff
      rw [(hF'.iteratedFDeriv ℂ (multiIndexList β).length).eq_of_nhds]
    by_cases h₁ : AnalyticAt ℝ (fun t => smallTaylorCoeff F₁ (0, complexify t) β) b
    · have h₂ : AnalyticAt ℝ (fun t => smallTaylorCoeff F₂ (0, complexify t) β) b := h₁.congr heq
      rw [dif_pos h₁, dif_pos h₂]
      exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 heq
    · have h₂ : ¬AnalyticAt ℝ (fun t => smallTaylorCoeff F₂ (0, complexify t) β) b :=
        fun h₂ => h₁ (h₂.congr heq.symm)
      rw [dif_neg h₁, dif_neg h₂]
  unfold FlagPresentation.flagEvaluation
  congr 1
  funext ν
  refine finsum_congr fun β => ?_
  rw [hgerm β]

theorem flagEvaluation_zero_fun (P : FlagPresentation E') :
    P.flagEvaluation (fun _ => (0 : ℂ)) = 0 := by
  have h0 : P.flagEvaluation (fun _ => (0 : ℂ)) = flagConstant m (fun _ : Space n => (0 : ℂ)) :=
    P.flagEvaluation_ordinary (h := fun _ => (0 : ℂ)) (V := Set.univ) isOpen_univ (Set.mem_univ _)
      analyticOnNhd_const
  have hg : ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
    unfold ordinaryGermAt
    rw [dif_pos analyticAt_const]
    rfl
  rw [h0]
  unfold flagConstant
  rw [hg, map_zero]

theorem flagEvaluation_list_sum (P : FlagPresentation E') {T : Type*} (L : List T)
    (f : T → (Fin P.count → ℂ) × ComplexSpace n → ℂ) {ρ : ℝ} {V : Set (ComplexSpace n)}
    (hρ : 0 < ρ) (hV : IsOpen V) (hb : complexify b ∈ V)
    (hf : ∀ s ∈ L, AnalyticOnNhd ℂ (f s) (Metric.ball 0 ρ ×ˢ V)) :
    P.flagEvaluation (fun y => (L.map fun s => f s y).sum) = (L.map fun s => P.flagEvaluation (f s)).sum := by
  induction L with
  | nil => simpa using flagEvaluation_zero_fun P
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs : P.SmallAnalytic (f s) := ⟨ρ, V, hρ, hV, hb, hf s List.mem_cons_self⟩
    have hrest : AnalyticOnNhd ℂ (fun y => (L.map fun s => f s y).sum) (Metric.ball 0 ρ ×ˢ V) := by
      have : ∀ s' ∈ L, AnalyticOnNhd ℂ (f s') (Metric.ball 0 ρ ×ˢ V) :=
        fun s' hs' => hf s' (List.mem_cons_of_mem _ hs')
      clear ih hs hf
      induction L with
      | nil => simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : (Fin P.count → ℂ) × ComplexSpace n =>
          (0 : ℂ)) _)
      | cons s' L ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact (this s' List.mem_cons_self).add (ih' fun s'' hs'' => this s'' (List.mem_cons_of_mem _ hs''))
    rw [P.flagEvaluation_add hs ⟨ρ, V, hρ, hV, hb, hrest⟩,
      ih fun s' hs' => hf s' (List.mem_cons_of_mem _ hs')]

end FlagEvalAux

/-! ### The slot side -/

section SlotSide

variable {A : PrimitiveFlagMap (.mixed S C) D}

theorem fastPoleRatio_unit_ne_zero (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (w : ComplexSpace n) : (fastPoleRatio g E).unit w ≠ 0 := by
  show g.ratioUnit E w ≠ 0
  unfold MixedUnbalancedGeometry.ratioUnit
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  have h1 := g.leading_pos 1
  have h0 := g.leading_pos 0
  have : (g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) ≠ 0 := by
    have hoc : otherMixedClock (1 : Fin 2) = 0 := by decide
    rw [hoc]
    exact div_ne_zero h1.ne' h0.ne'
  exact_mod_cast this

theorem fastShiftAction_zero (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (x : FastActionPoint g) :
    fastShiftAction g ω ν 0 x = x := by
  unfold fastShiftAction
  rw [Prod.fst_zero, fastSlotShift_zero, Prod.snd_zero, add_zero]

theorem fastShiftAction_add (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (u v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (x : FastActionPoint g) :
    fastShiftAction g ω ν v (fastShiftAction g ω ν u x) = fastShiftAction g ω ν (v + u) x := by
  unfold fastShiftAction
  simp only [Prod.fst_add, Prod.snd_add, fastSlotShift_add, add_assoc, add_comm u.2 v.2]

theorem fastShiftAction_continuousAt (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (x : FastActionPoint g)
    (v₀ : (ℂ × ℂ) × MixedCoefficientPoint S) : ContinuousAt (fun v => fastShiftAction g ω ν v x) v₀ := by
  have h := (analyticOnNhd_fastShiftAction g ω ν (v₀, x) (Set.mem_univ _)).continuousAt
  have hf : ContinuousAt (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (v, x)) v₀ :=
    continuousAt_id.prodMk continuousAt_const
  exact ContinuousAt.comp (g := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × FastActionPoint g =>
    fastShiftAction g ω ν q.1 q.2) (f := fun v => (v, x)) h hf

/-- The open set of points where the shift rules of the fast slot terms hold. -/
def fastRuleSet (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (O : Set (MixedCoefficientPoint S)) :
    Set (FastActionPoint g) :=
  {x | x.2 ∈ O ∧ 1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t ≠ 0 ∧
    1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t ≠ 0}

theorem isOpen_fastRuleSet (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) : IsOpen (fastRuleSet g E O) := by
  have hc0 : Continuous fun x : FastActionPoint g => 1 + ∑ t, (fastPoleRatio g E).denominator t x.1.2 * x.1.1 t := by
    simp only [fastPoleRatio]
    fun_prop
  have hc1 : Continuous fun x : FastActionPoint g => 1 + ∑ t, (fastPoleRatio g E).numerator t x.1.2 * x.1.1 t := by
    simp only [fastPoleRatio]
    fun_prop
  exact (hO.preimage continuous_snd).inter ((isOpen_ne_fun hc0 continuous_const).inter
    (isOpen_ne_fun hc1 continuous_const))

/-- The admissible fast slot terms for the damping degree `N`. -/
def FastSlotAdmissible (O : Set (MixedCoefficientPoint S)) (N : ℕ)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) : Prop :=
  AnalyticOnNhd ℂ s.1 O ∧ (s.2.shift + s.2.ld = N ∨ ∀ pt ∈ O, s.1 pt = 0)

theorem fastSlot_actionJet_eq (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (ω r : ℝ)
    (charge : Bool) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) (N : ℕ)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (hs : FastSlotAdmissible O N s) (w : List (Fin a)) :
    (∀ s' ∈ termListJet C (fastSlotStep ω (fastChargeWeight r) charge) w [s], FastSlotAdmissible O N s') ∧
      ∀ x ∈ fastRuleSet g E O, actionJet C (fastShiftAction g ω r) (fastSlotTerm g E charge s) w x =
        termListFun (fastSlotTerm g E charge) (termListJet C (fastSlotStep ω (fastChargeWeight r) charge) w [s]) x := by
  have hfun : fastSlotTerm g E charge s = termListFun (fastSlotTerm g E charge) [s] := by
    funext x
    simp [termListFun]
  rw [hfun]
  refine actionJet_termListFun C (fastShiftAction g ω r) (fastSlotTerm g E charge)
    (fastSlotStep ω (fastChargeWeight r) charge) (isOpen_fastRuleSet g E hO)
    (fun x _ => fastShiftAction_continuousAt g ω r x 0) (fastShiftAction_zero g ω r)
    (FastSlotAdmissible O N) ?_ ?_ w [s] (by simpa using hs)
  · intro s' hs' x hx d
    exact fastSlotTerm_shift_fderiv g E ω r charge s' x ((hs'.1 x.2 hx.1).differentiableAt) hx.2.1 hx.2.2
      (fastPoleRatio_unit_ne_zero g E x.1.2) d
  · intro s' hs' d s'' hs''
    exact (fastSlotStep_classes_equiv ω (fastChargeWeight r) charge N d hO s' hs'.1 hs'.2).1 s'' hs''

theorem fastSlotClassList_jet_equiv (ω χ : ℝ) (charge : Bool) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (N : ℕ) (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (hs : FastSlotAdmissible O N s)
    (w : List (Fin a)) :
    (∀ s' ∈ termListJet C (fastSlotStep ω χ charge) w [s], FastSlotAdmissible O N s') ∧
      ClockClassEquiv O (fastSlotClassList (termListJet C (fastSlotStep ω χ charge) w [s]))
        (clockClassJet C (ω * (N : ℝ), if charge then χ else 0) w [(s.1, fastSlotPowersClass s.2)]) := by
  induction w with
  | nil =>
    refine ⟨by simpa [termListJet] using hs, ?_⟩
    intro κ pt _
    rfl
  | cons j w ih =>
    obtain ⟨hadm, heq⟩ := ih
    set d := mixedDirection (C.layout (Pi.single j 1))
    have hadm' : ∀ s' ∈ termListJet C (fastSlotStep ω χ charge) (j :: w) [s], FastSlotAdmissible O N s' := by
      intro s' hs'
      simp only [termListJet, List.mem_flatMap] at hs'
      obtain ⟨s₀, hs₀, hs'⟩ := hs'
      exact (fastSlotStep_classes_equiv ω χ charge N d hO s₀ (hadm s₀ hs₀).1 (hadm s₀ hs₀).2).1 s' hs'
    refine ⟨hadm', ?_⟩
    have h1 : ClockClassEquiv O (fastSlotClassList (termListJet C (fastSlotStep ω χ charge) (j :: w) [s]))
        ((fastSlotClassList (termListJet C (fastSlotStep ω χ charge) w [s])).flatMap
          (clockClassStep (ω * (N : ℝ), if charge then χ else 0) d)) := by
      show ClockClassEquiv O (((termListJet C (fastSlotStep ω χ charge) w [s]).flatMap
          (fastSlotStep ω χ charge d)).map fun s => (s.1, fastSlotPowersClass s.2)) _
      rw [List.map_flatMap]
      unfold fastSlotClassList
      rw [List.flatMap_map]
      exact ClockClassEquiv.flatMap _ _ _ fun s₀ hs₀ =>
        (fastSlotStep_classes_equiv ω χ charge N d hO s₀ (hadm s₀ hs₀).1 (hadm s₀ hs₀).2).2
    have han : ClockClassAnalytic O (fastSlotClassList (termListJet C (fastSlotStep ω χ charge) w [s])) := by
      intro s' hs'
      simp only [fastSlotClassList, List.mem_map] at hs'
      obtain ⟨s₀, hs₀, rfl⟩ := hs'
      exact (hadm s₀ hs₀).1
    have hsingle : ClockClassAnalytic O [(s.1, fastSlotPowersClass s.2)] := by
      intro s' hs'
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact hs.1
    exact h1.trans (clockClassStep_flatMap_equiv _ d hO han (clockClassJet_analytic C _ hO w hsingle) heq).2

theorem flagConstant_zero_of_eventually {g₀ : Space n → ℂ} (h : g₀ =ᶠ[𝓝 b] fun _ => 0) :
    flagConstant (b := b) m g₀ = 0 := by
  rw [flagConstant_congr_of_eventuallyEq h]
  have hg : ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
    unfold ordinaryGermAt
    rw [dif_pos analyticAt_const]
    rfl
  unfold flagConstant
  rw [hg, map_zero]

/-- **Slot side.** The flag evaluation of the jet of an admissible fast slot term along the shift action is the flag
value of the class jet of the term, at the rates `(ω N, r)` (`r` only with the charge argument). -/
theorem fastSlotTerm_jet_flagEvaluation (h : S.damped = true) (g : MixedUnbalancedGeometry A 1) (r : ℕ)
    (charge : Bool) (hcharge : charge = true → r ≠ 0) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (hbO : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) ∈ O)
    {ρ : ℝ} {V : Set (ComplexSpace n)} (hρ : 0 < ρ) (hV : IsOpen V) (hbV : complexify b ∈ V)
    (hVdom : V ⊆ (fastChartData A).ordinaryDomain) (hVO : ∀ w ∈ V, fastCoefficientPoint (fastChartData A) w ∈ O)
    (hθ : ∀ y ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) ρ ×ˢ V,
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t ≠ 0)
    (hφ : ContinuousAt (mixedBoundedPoint A) b) (hφb : mixedBoundedPoint A b ∈ O)
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
      AnalyticAt ℝ (fun t => f (mixedBoundedPoint A t)) b)
    (N : ℕ) (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (hs : FastSlotAdmissible O N s)
    (w : List (Fin a)) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
        (fun y => actionJet C (fastShiftAction g (fastOmega S : ℝ) r) (fastSlotTerm g (fastExtension D) charge s) w
          (y, fastCoefficientPoint (fastChartData A) y.2)) =
      clockClassEval A (mixedBoundedPoint A) ((fastOmega S : ℝ) * (N : ℝ), if charge then (r : ℝ) else 0)
        (clockClassJet C ((fastOmega S : ℝ) * (N : ℝ), if charge then (r : ℝ) else 0) w
          [(s.1, fastSlotPowersClass s.2)]) := by
  set E := fastExtension D
  set Y := fastChartData A
  set P := fastBasePres g Y (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)
  set ω : ℝ := (fastOmega S : ℝ)
  set ρc : ℝ × ℝ := (ω * (N : ℝ), if charge then (r : ℝ) else 0)
  have hχ : (if charge then fastChargeWeight (r : ℝ) else 0) = if charge then (r : ℝ) else 0 := by
    cases charge with
    | false => rfl
    | true =>
      have hr : (r : ℝ) ≠ 0 := by exact_mod_cast hcharge rfl
      simp [fastChargeWeight, hr]
  obtain ⟨hadm, hjet⟩ := fastSlot_actionJet_eq g E ω r charge hO N s hs w
  set Lw := termListJet C (fastSlotStep ω (fastChargeWeight r) charge) w [s]
  have hball : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, (y, fastCoefficientPoint Y y.2) ∈ fastRuleSet g E O :=
    fun y hy => ⟨hVO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  have h1 : P.flagEvaluation (fun y => actionJet C (fastShiftAction g ω r) (fastSlotTerm g E charge s) w
      (y, fastCoefficientPoint Y y.2)) =
      P.flagEvaluation (fun y => (Lw.map fun s' => fastSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2)).sum) :=
    flagEvaluation_congr_ball P hρ hV hbV fun y hy => hjet _ (hball y hy)
  have hanalytic : ∀ s' ∈ Lw, AnalyticOnNhd ℂ (fun y => fastSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2))
      (Metric.ball 0 ρ ×ˢ V) := by
    intro s' hs' y hy
    exact fastSlotTerm_analyticOnNhd g charge s' (hadm s' hs').1 y
      ⟨hVdom hy.2, hVO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  rw [h1, flagEvaluation_list_sum P Lw _ hρ hV hbV hanalytic]
  have hW := fast_flagEvaluation_invW g (r : ℝ) (Nat.cast_nonneg r)
  have hnear : ∀ᶠ t in 𝓝 b, mixedBoundedPoint A t ∈ O := hφ.preimage_mem_nhds (hO.mem_nhds hφb)
  have hterm : ∀ s' ∈ Lw, P.flagEvaluation (fun y => fastSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2)) =
      flagConstant m (fun t => s'.1 (mixedBoundedPoint A t)) * clockClassArray A ρc (fastSlotPowersClass s'.2) := by
    intro s' hs'
    rw [fastSlotTerm_flagEvaluation h g r charge hcharge hW hO hbO s' (hadm s' hs').1]
    rcases (hadm s' hs').2 with hN' | hz
    · rw [hN']
    · have h0 : flagConstant (b := b) m (fun t => s'.1 (mixedBoundedPoint A t)) = 0 := by
        apply flagConstant_zero_of_eventually
        filter_upwards [hnear] with t ht
        exact hz _ ht
      rw [h0, zero_mul, zero_mul]
  refine (congrArg List.sum (List.map_congr_left hterm)).trans ?_
  have hlist : (Lw.map fun s' => flagConstant (b := b) m (fun t => s'.1 (mixedBoundedPoint A t)) *
      clockClassArray A ρc (fastSlotPowersClass s'.2)).sum =
      clockClassEval A (mixedBoundedPoint A) ρc (fastSlotClassList Lw) := by
    unfold clockClassEval fastSlotClassList
    rw [List.map_map]
    rfl
  refine hlist.trans ?_
  obtain ⟨-, heq⟩ := fastSlotClassList_jet_equiv (C := C) ω (fastChargeWeight r) charge hO N s hs w
  rw [hχ] at heq
  have han : ClockClassAnalytic O (fastSlotClassList Lw) := by
    intro s' hs'
    simp only [fastSlotClassList, List.mem_map] at hs'
    obtain ⟨s₀, hs₀, rfl⟩ := hs'
    exact (hadm s₀ hs₀).1
  have hsingle : ClockClassAnalytic O [(s.1, fastSlotPowersClass s.2)] := by
    intro s' hs'
    simp only [List.mem_singleton] at hs'
    subst hs'
    exact hs.1
  exact clockClassEval_equiv A ρc hO hφ hφb hφa han (clockClassJet_analytic C ρc hO w hsingle) heq

end SlotSide

/-! ### The fast-damping values -/

section FastAssembly

variable {A : PrimitiveFlagMap (.mixed S C) D}

theorem mixedOutputJet_congr_ball (C : MixedCertificate K S) {f₁ f₂ : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    {ρ : ℝ} (h : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ, f₁ v = f₂ v) (w : List (Fin a)) :
    ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      mixedOutputJet C f₁ w v = mixedOutputJet C f₂ w v := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    intro v hv
    show fderiv ℂ (mixedOutputJet C f₁ w) v _ = fderiv ℂ (mixedOutputJet C f₂ w) v _
    have hev : mixedOutputJet C f₁ w =ᶠ[𝓝 v] mixedOutputJet C f₂ w :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) ih
    rw [hev.fderiv_eq]

theorem mixedOutputJet_zero_fun (C : MixedCertificate K S) (w : List (Fin a)) :
    mixedOutputJet C (fun _ : (ℂ × ℂ) × MixedCoefficientPoint S => (0 : ℂ)) w = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext v
    show fderiv ℂ (mixedOutputJet C (fun _ => (0 : ℂ)) w) v _ = 0
    rw [ih]
    simp

theorem clockClassJet_nil (C : MixedCertificate K S) (ρ : ℝ × ℝ) (w : List (Fin a)) :
    clockClassJet C ρ w ([] : ClockClassList S) = [] := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [clockClassJet, ih]

theorem clockClassEval_jet_zero (A : PrimitiveFlagMap (.mixed S C) D) (ρ : ℝ × ℝ)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) (hφ : ContinuousAt (mixedBoundedPoint A) b)
    (hφb : mixedBoundedPoint A b ∈ O)
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
      AnalyticAt ℝ (fun t => f (mixedBoundedPoint A t)) b) (κ : ℤ × ℤ) (w : List (Fin a)) :
    clockClassEval (b := b) A (mixedBoundedPoint A) ρ
      (clockClassJet C ρ w [((fun _ => (0 : ℂ)), κ)]) = 0 := by
  have h0 : ClockClassAnalytic O [((fun _ : MixedCoefficientPoint S => (0 : ℂ)), κ)] := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact analyticOnNhd_const
  have heq : ClockClassEquiv O [((fun _ : MixedCoefficientPoint S => (0 : ℂ)), κ)] [] := by
    intro κ' pt _
    simp [clockClassSum]
  have hj := clockClassJet_equiv C ρ hO w h0 (fun s hs => by simp at hs) heq
  rw [clockClassJet_nil] at hj
  rw [clockClassEval_equiv A ρ hO hφ hφb hφa (clockClassJet_analytic C ρ hO w h0) (fun s hs => by simp at hs) hj]
  simp [clockClassEval]

theorem mixedComplexLayout_analyticAt (C : MixedCertificate K S) (y : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

theorem mixedComplexLayout_complexify (C : MixedCertificate K S) (y : Space a) :
    mixedComplexLayout C (complexify y) = mixedDirection (C.layout y) := by
  classical
  have hdecomp : y = ∑ j : Fin a, y j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using (Finset.univ_sum_single y).symm
  have hlayout : C.layout y = ∑ j : Fin a, y j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  ext <;>
    simp only [mixedComplexLayout, mixedDirection, complexify, hlayout, Finset.sum_apply,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

theorem fastCoefficientPoint_analyticAt (A : PrimitiveFlagMap (.mixed S C) D) {w : ComplexSpace n}
    (hw : ∀ j : Fin a, w ∈ ((fastChartData A).bounded j).domain) :
    AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) w := by
  have hvals : AnalyticAt ℂ (fun w : ComplexSpace n => fun j : Fin a => ((fastChartData A).bounded j).value w) w :=
    analyticAt_pi_iff.mpr fun j => ((fastChartData A).bounded j).analytic _ (hw j)
  exact analyticAt_snd.comp ((mixedComplexLayout_analyticAt C _).comp hvals)

theorem mixedBoundedPoint_eventually_eq (A : PrimitiveFlagMap (.mixed S C) D) :
    ∀ᶠ t in 𝓝 b, mixedBoundedPoint A t = fastCoefficientPoint (fastChartData A) (complexify t) := by
  filter_upwards [Metric.ball_mem_nhds b (fastExtension D).radius_positive] with t ht
  show mixedKernelPoint C (A.boundedArguments t) =
    (mixedComplexLayout C (fun j => ((fastChartData A).bounded j).value (complexify t))).2
  have hvals : (fun j => ((fastChartData A).bounded j).value (complexify t)) = complexify (A.boundedArguments t) :=
    funext fun j => ((fastChartData A).bounded j).real_agreement t ht
  rw [hvals, mixedComplexLayout_complexify]
  rfl

theorem complexify_analyticAt (t : Space n) : AnalyticAt ℝ (fun s : Space n => complexify s) t := by
  let L : Space n →L[ℝ] ComplexSpace n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have hL : (fun s : Space n => complexify s) = L := by
    funext s
    rfl
  rw [hL]
  exact L.analyticAt t

theorem mixedBoundedPoint_props (A : PrimitiveFlagMap (.mixed S C) D) {O : Set (MixedCoefficientPoint S)}
    (hO : IsOpen O) (hbO : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) ∈ O) :
    ContinuousAt (mixedBoundedPoint A) b ∧ mixedBoundedPoint A b ∈ O ∧
      ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
        AnalyticAt ℝ (fun t => f (mixedBoundedPoint A t)) b := by
  have hev : mixedBoundedPoint A =ᶠ[𝓝 b] fun t => fastCoefficientPoint (fastChartData A) (complexify t) :=
    mixedBoundedPoint_eventually_eq A
  have hdom : ∀ j : Fin a, complexify b ∈ ((fastChartData A).bounded j).domain := fun j =>
    ((fastChartData A).bounded j).ball_domain b (Metric.mem_ball_self (fastExtension D).radius_positive)
  have hF : AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) (complexify b) :=
    fastCoefficientPoint_analyticAt A hdom
  have hFr : AnalyticAt ℝ (fun t : Space n => fastCoefficientPoint (fastChartData A) (complexify t)) b :=
    hF.restrictScalars.comp (complexify_analyticAt b)
  refine ⟨hFr.continuousAt.congr hev.symm, ?_, ?_⟩
  · rw [hev.self_of_nhds]
    exact hbO
  · intro f hf
    have hfa : AnalyticAt ℂ f (fastCoefficientPoint (fastChartData A) (complexify b)) := hf _ hbO
    have hcomp : AnalyticAt ℝ (f ∘ fun t : Space n => fastCoefficientPoint (fastChartData A) (complexify t)) b :=
      AnalyticAt.comp (hfa.restrictScalars (𝕜 := ℝ)) hFr
    exact hcomp.congr (hev.mono fun t ht => by simp only [Function.comp, ht])

theorem fast_one_add_theta_ne (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (c : Fin 2) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ < 2 * κ.slot) :
    1 + ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t ≠ 0 := by
  have hsum : ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
    rw [← Equiv.sum_comp (fastSlotEquiv g)]
    simp only [Equiv.symm_apply_apply]
  have hcoef : κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤ 1 / 8 := by
    have h1 := κ.slot_small
    have h2 : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
        1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
      have : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
          ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
        apply Finset.sum_le_sum
        intro s _
        rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
        · linarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
        · linarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
      linarith
    calc κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖
        ≤ κ.slot * (1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) :=
          mul_le_mul_of_nonneg_left h2 κ.slot_pos.le
      _ ≤ 1 / 8 := h1
  have hbound : ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ ≤ 1 / 4 := by
    calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖
        ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (2 * κ.slot) := by
          apply Finset.sum_le_sum
          intro t _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hz t).le (norm_nonneg _)
      _ = 2 * (κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) := by
          rw [← Finset.sum_mul, hsum]
          ring
      _ ≤ 1 / 4 := by linarith
  intro h0
  have : ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t = -1 := by linear_combination h0
  rw [this] at hbound
  norm_num at hbound

theorem fastTerminal_leadIndex_of_first' {m : ℕ} (c : Space m) (l : Fin m) (hpos : c l ≠ 0)
    (hbefore : ∀ i : Fin m, i < l → c i = 0) : leadIndex c = (l : WithTop (Fin m)) := by
  classical
  unfold leadIndex
  apply le_antisymm
  · apply Finset.min_le
    simp [hpos]
  · apply Finset.le_min
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun hlt => hb (hbefore b hlt))

theorem fast_regime_order_gt (g : MixedUnbalancedGeometry A 1) : (mixedRegime A).order = .gt := by
  have hlead : ∀ j : Fin 2, leadIndex (clockCoefficient (A.clockExpression j)) =
      ((g.leadingNode j : Fin m) : WithTop (Fin m)) := by
    intro j
    rw [g.primary_eq j]
    exact fastTerminal_leadIndex_of_first' _ _ (g.leading_pos j).ne' (g.leading_before j)
  have hother : otherMixedClock 1 = 0 := by decide
  have hdom := g.dominant_earlier
  rw [hother] at hdom
  unfold mixedRegime
  show compare (leadIndex (clockCoefficient (A.clockExpression 0)))
    (leadIndex (clockCoefficient (A.clockExpression 1))) = Ordering.gt
  rw [hlead 0, hlead 1]
  exact compare_gt_iff_gt.mpr (WithTop.coe_lt_coe.mpr hdom)

theorem fast_recipeJet_summable (h : S.damped = true) (g : MixedUnbalancedGeometry A 1) (word : List (Fin a))
    (sign : Bool) : FlagFamilySummable (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign) := by
  obtain ⟨delta, hd, hs⟩ := fastRecipe_index_supported h C
  exact fastRecipeJet_summable_of_envelopes C delta A word
    (fun lcut _ wcut _ => fastFormalFamily_summable h delta hd (mixedRegime A) (fast_regime_order_gt g) A rfl
      lcut wcut) (fastRecipeJet_envelope C delta hs A word) sign

theorem mixedFastRecipe_at_numbering (C : MixedCertificate K S) (t : MixedFastRecipeIndex) (sign : Bool) :
    (mixedFastRecipe C).coefficient sign (mixedFastRecipeNumbering t) =
        (fun xb _ _ => fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2 (mixedKernelPoint C xb)) ∧
      (mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t) = mixedFastRecipeMonomial t := by
  classical
  have hex : ∃ t', mixedFastRecipeNumbering t' = mixedFastRecipeNumbering t := ⟨t, rfl⟩
  have hch : hex.choose = t :=
    (Countable.exists_injective_nat MixedFastRecipeIndex).choose_spec hex.choose_spec
  refine ⟨?_, ?_⟩
  · funext xb oL oW
    simp only [mixedFastRecipe]
    rw [dif_pos hex, hch]
  · simp only [mixedFastRecipe]
    rw [dif_pos hex, hch]

/-- The slot powers of a fast recipe index: `D ^ (⌊τ/ω⌋ - ℓ) (L·D) ^ ℓ h ^ i`. -/
def fastRecipeSlotPowers (S : MixedSpec) (t : MixedFastRecipeIndex) : FastSlotPowers :=
  ⟨⌊(t.2.1 : ℝ) / (fastOmega S : ℝ)⌋₊ - t.2.2.1, t.2.2.1, t.2.2.2, 0, 0⟩

theorem fastRecipeSeriesTerm_eq_slotTerm (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (r Q : ℕ)
    (t : MixedFastRecipeIndex) (ht : t.1 = r ∧ t.2.2.2 < Q) (x : FastActionPoint g) :
    fastRecipeSeriesTerm g E r Q t x =
      fastSlotTerm g E (decide (r ≠ 0))
        (fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2, fastRecipeSlotPowers S t) x := by
  obtain ⟨t1, τ, ℓ, i⟩ := t
  obtain ⟨h1, hi⟩ := ht
  simp only at h1 hi
  subst h1
  have hex : mixedMonomialClockExcess (mixedFastRecipeMonomial (t1, τ, ℓ, i)) = ℓ := by
    simp [mixedMonomialClockExcess, mixedFastRecipeMonomial]
  unfold fastRecipeSeriesTerm
  rw [if_pos ⟨rfl, hi⟩]
  unfold fastMonomialSlotForm fastSlotTerm
  rw [hex]
  simp only [mixedFastRecipeMonomial, fastRecipeSlotPowers, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Int.toNat_natCast, pow_zero, mul_one, Nat.cast_eq_zero, tsub_zero]
  by_cases h0 : t1 = 0
  · subst h0
    simp
    ring
  · simp [h0]
    ring

theorem fastBox_props (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    IsOpen κ.box ∧ complexify b ∈ κ.box ∧ κ.box ⊆ (fastChartData A).ordinaryDomain ∧
      ∀ w ∈ κ.box, fastCoefficientPoint (fastChartData A) w ∈
        {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧ ‖x.2.2.1‖ < 2 * κ.state ∧
          ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} := by
  refine ⟨κ.box_open, κ.germ_mem_box, ?_, ?_⟩
  · intro w hw
    apply κ.ball_inside
    have h1 := κ.box_inner hw
    rw [Metric.mem_ball] at h1 ⊢
    have := κ.radius_pos
    linarith
  · intro w hw
    refine ⟨?_, ?_, ?_⟩
    · linarith [κ.amplitude_cover w hw, κ.amplitude_pos]
    · linarith [κ.state_cover w hw, κ.state_pos]
    · linarith [κ.parameter_cover w hw, κ.parameter_pos]

theorem isOpen_fastCoefficientRoom {Φ : MixedFastChartLibrary S} {g : MixedUnbalancedGeometry A 1}
    (κ : MixedFastConstants g Φ) :
    IsOpen {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧ ‖x.2.2.1‖ < 2 * κ.state ∧
      ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} := by
  have hamp : Continuous fun x : MixedCoefficientPoint S => fastAmplitudes x := by
    unfold fastAmplitudes
    exact continuous_pi fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact (continuous_apply j).comp continuous_fst
      · simp only [Fin.append_right]
        exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  exact (isOpen_lt (continuous_norm.comp hamp) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const)) continuous_const))

/-- **Term identity.** For a selected recipe index, the flag evaluation of the word jet of its term in the series of the
stage-true value is the sum of the terms of the recipe jet coming from that index. -/
theorem fast_term_identity (h : S.damped = true) (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (r : ℕ) (p : ℤ) (sign : Bool) (t : MixedFastRecipeIndex)
    (ht : t.1 = r ∧ t.2.2.2 < fastGevreyDegree κ.gevrey p) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀le : s₀ ≤ 2 * κ.slot) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
        (fun y => mixedOutputJet C (fun v => fastRecipeSeriesTerm g (fastExtension D) r
          (fastGevreyDegree κ.gevrey p) t
          (fastShiftAction g (fastOmega S : ℝ) r v (y, fastCoefficientPoint (fastChartData A) y.2))) word 0) =
      ∑ q ∈ Finset.range (11 ^ word.length),
        mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign
          (11 ^ word.length * mixedFastRecipeNumbering t + q) := by
  classical
  set E := fastExtension D
  set Y := fastChartData A
  set ω : ℝ := (fastOmega S : ℝ)
  set Q := fastGevreyDegree κ.gevrey p
  set P := fastBasePres g Y (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)
  set O := {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧ ‖x.2.2.1‖ < 2 * κ.state ∧
      ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} with hOdef
  have hO : IsOpen O := isOpen_fastCoefficientRoom κ
  obtain ⟨hboxo, hbbox, hboxdom, hboxO⟩ := fastBox_props (b := b) g κ
  have hbO : fastCoefficientPoint Y (fun j => (b j : ℂ)) ∈ O := hboxO _ hbbox
  obtain ⟨hφ, hφb, hφa⟩ := mixedBoundedPoint_props A hO hbO
  set c := fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2
  have hc : AnalyticOnNhd ℂ c O := fastTerminalCoefficient_analyticOnNhd κ _ _ _ _
  obtain ⟨hcoef0, hmon0⟩ := mixedFastRecipe_at_numbering C t sign
  have hcoef : ∀ (xb : Space a) (oL oW : ℝ), mixedKernelPoint C xb ∈ O →
      (mixedFastRecipe C).coefficient sign (mixedFastRecipeNumbering t) xb oL oW = c (mixedKernelPoint C xb) := by
    intro xb oL oW _
    rw [hcoef0]
  have hslope : ((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)).slope = 0 := by
    rw [hmon0]
    rfl
  have hL : IsUnit (formalClock D (A.clockExpression 0)) :=
    (primary_formalClock_unit A 0 (g.primary_eq 0)).1
  have hW : IsUnit (formalClock D (A.clockExpression 1)) :=
    (primary_formalClock_unit A 1 (g.primary_eq 1)).1
  have hrecipe := recipeJet_terms_eq_classEval A (mixedFastRecipe C) sign (mixedFastRecipeNumbering t) hO c hc
    hcoef hslope hL hW hφ hφb hφa word
  rw [hrecipe]
  -- the jet of the term along the shift action
  have hjetfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n => mixedOutputJet C (fun v =>
      fastRecipeSeriesTerm g E r Q t (fastShiftAction g ω r v (y, fastCoefficientPoint Y y.2))) word 0) =
      fun y : (Fin P.count → ℂ) × ComplexSpace n => actionJet C (fastShiftAction g ω r) (fastSlotTerm g E (decide (r ≠ 0)) (c, fastRecipeSlotPowers S t))
        word (y, fastCoefficientPoint Y y.2) := by
    funext y
    have hG : fastRecipeSeriesTerm g E r Q t = fastSlotTerm g E (decide (r ≠ 0)) (c, fastRecipeSlotPowers S t) :=
      funext fun x => fastRecipeSeriesTerm_eq_slotTerm g E r Q t ht x
    rw [hG, mixedOutputJet_action_eq C (fastShiftAction g ω r) (fastShiftAction_add g ω r), fastShiftAction_zero]
  refine (congrArg (fun F : (Fin P.count → ℂ) × ComplexSpace n → ℂ => P.flagEvaluation F) hjetfun).trans ?_
  have hθ : ∀ y ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) s₀ ×ˢ κ.box,
      1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t ≠ 0 := by
    intro y hy
    have hz : ∀ t, ‖y.1 t‖ < 2 * κ.slot := fun t =>
      lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y.1 t) (by simpa using hy.1)) hs₀le
    exact ⟨fast_one_add_theta_ne g κ 0 y.1 hz, fast_one_add_theta_ne g κ 1 y.1 hz⟩
  by_cases hzero : c = fun _ => 0
  · -- the coefficient vanishes: both sides are zero
    have hcz : (c, fastRecipeSlotPowers S t) = ((fun _ => (0 : ℂ)), fastRecipeSlotPowers S t) := by rw [hzero]
    have hadm : FastSlotAdmissible O 0 (c, fastRecipeSlotPowers S t) :=
      ⟨hc, Or.inr fun pt _ => by rw [hzero]⟩
    rw [fastSlotTerm_jet_flagEvaluation h g r (decide (r ≠ 0)) (fun hr => of_decide_eq_true hr) hO hbO hs₀ hboxo
      hbbox hboxdom hboxO hθ hφ hφb hφa 0 _ hadm word]
    simp only [hzero]
    rw [clockClassEval_jet_zero A _ hO hφ hφb hφa, clockClassEval_jet_zero A _ hO hφ hφb hφa]
  · obtain ⟨hτ, hℓ⟩ := fastTerminalCoefficient_charge_multiple h t.1 t.2.1 t.2.2.1 t.2.2.2 hzero
    set N := ⌊(t.2.1 : ℝ) / ω⌋₊
    have hadm : FastSlotAdmissible O N (c, fastRecipeSlotPowers S t) := by
      refine ⟨hc, Or.inl ?_⟩
      show N - t.2.2.1 + t.2.2.1 = N
      omega
    rw [fastSlotTerm_jet_flagEvaluation h g r (decide (r ≠ 0)) (fun hr => of_decide_eq_true hr) hO hbO hs₀ hboxo
      hbbox hboxdom hboxO hθ hφ hφb hφa N _ hadm word]
    have hρ : ((ω * (N : ℝ), if decide (r ≠ 0) = true then (r : ℝ) else 0) : ℝ × ℝ) =
        (((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)).rate 0,
          ((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)).rate 1) := by
      rw [hmon0]
      simp only [mixedFastRecipeMonomial, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Prod.ext ?_ ?_
      · exact hτ.symm
      · simp only [← ht.1]
        by_cases h0 : t.1 = 0
        · simp [h0]
        · simp [h0]
    have hcl : fastSlotPowersClass (fastRecipeSlotPowers S t) =
        mixedMonomialClass ((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)) := by
      rw [hmon0]
      simp [fastSlotPowersClass, fastRecipeSlotPowers, mixedMonomialClass, mixedFastRecipeMonomial]
    rw [hρ, hcl]

theorem mixedFastRecipeNumbering_injective : Function.Injective mixedFastRecipeNumbering :=
  (Countable.exists_injective_nat MixedFastRecipeIndex).choose_spec

open Classical in
/-- After the ratio transition, at every exponent the flag evaluation of the word jet of the presentation value of a
natural charge `r` at bin `p` has the coefficient of the selected terms of the word jet of the endpoint recipe
(the statement of `fastValue_true_flagEvaluation_coeff`). Source: `08-mixed.tex:918–927,1009–1022,1130–1135,1166–1183`. -/
theorem fastValue_true_flagEvaluation_coeff_aux (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (r : ℕ) (p : ℤ) (sign : Bool) (e : Space m) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey (r : ℝ) true p)).coeff (exponentOfCoordinates m e) =
      ∑ᶠ q : ℕ, if FastRecipeJetSelected r (fastGevreyDegree κ.gevrey p) word.length q then
        (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff (exponentOfCoordinates m e)
      else 0 := by
  set E := fastExtension D
  set Y := fastChartData A
  set ω : ℝ := (fastOmega S : ℝ)
  set Q := fastGevreyDegree κ.gevrey p
  set P := fastBasePres g Y (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)
  set n₀ := word.length
  set Ψ := fastShiftAction g ω (r : ℝ)
  obtain ⟨u, hu, hGan, hGsum⟩ := fastRecipeSeries_hasSum g Φ κ r p
  obtain ⟨s₀, ρ₀, hs₀, hρ₀, hmem⟩ := exists_fastShiftAction_mem_region g κ (r : ℝ)
  obtain ⟨K₀, hK₀, hcauchy⟩ := norm_mixedOutputJet_le C word
  obtain ⟨hboxo, hbbox, hboxdom, hboxO⟩ := fastBox_props (b := b) g κ
  set s₁ := min s₀ κ.slot
  have hs₁ : 0 < s₁ := lt_min hs₀ κ.slot_pos
  have hs₁le : s₁ ≤ 2 * κ.slot := (min_le_right _ _).trans (by linarith [κ.slot_pos])
  set U := Metric.ball (0 : Fin P.count → ℂ) s₁ ×ˢ κ.box
  have hUo : IsOpen U := Metric.isOpen_ball.prod hboxo
  have hmemU : ∀ y ∈ U, ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ₀,
      Ψ v (y, fastCoefficientPoint Y y.2) ∈ fastSeriesRegion g κ := by
    intro y hy v hv
    refine hmem y (fun t => ?_) hy.2 v hv
    have h1 : ‖y.1‖ < s₁ := by simpa using hy.1
    exact lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y.1 t) h1) (min_le_left _ _)
  set G : MixedFastRecipeIndex → FastActionPoint g → ℂ := fun t => fastRecipeSeriesTerm g E r Q t
  have hshiftAn : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, ∀ v,
      AnalyticAt ℂ (fun v' => Ψ v' (y, fastCoefficientPoint Y y.2)) v := by
    intro y v
    have h1 := analyticOnNhd_fastShiftAction g ω (r : ℝ) (v, (y, fastCoefficientPoint Y y.2)) (Set.mem_univ _)
    exact AnalyticAt.comp (g := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × FastActionPoint g =>
      fastShiftAction g ω (r : ℝ) q.1 q.2) (f := fun v' => (v', (y, fastCoefficientPoint Y y.2))) h1
      (analyticAt_id.prod analyticAt_const)
  have hGv : ∀ t, ∀ y ∈ U, AnalyticOnNhd ℂ (fun v => G t (Ψ v (y, fastCoefficientPoint Y y.2)))
      (Metric.ball 0 ρ₀) := by
    intro t y hy v hv
    exact AnalyticAt.comp (g := G t) (f := fun v' => Ψ v' (y, fastCoefficientPoint Y y.2))
      (hGan t _ (hmemU y hy v hv)) (hshiftAn y v)
  have hGb : ∀ t, ∀ y ∈ U, ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ₀,
      ‖G t (Ψ v (y, fastCoefficientPoint Y y.2))‖ ≤ u t :=
    fun t y hy v hv => (hGsum _ (hmemU y hy v hv)).1 t
  set Fj : MixedFastRecipeIndex → (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun t y =>
    mixedOutputJet C (fun v => G t (Ψ v (y, fastCoefficientPoint Y y.2))) word 0
  have hFsum : ∀ y ∈ U, HasSum (fun t => Fj t y) (fastValue g Y Φ word κ.cutoff κ.gevrey (r : ℝ) true p y) := by
    intro y hy
    have h1 := mixedOutputJet_hasSum C word (fun t v => G t (Ψ v (y, fastCoefficientPoint Y y.2))) hρ₀ hu
      (fun t => hGv t y hy) (fun t v hv => hGb t y hy v hv)
    have h2 : mixedOutputJet C (fun v => ∑' t, G t (Ψ v (y, fastCoefficientPoint Y y.2))) word 0 =
        fastValue g Y Φ word κ.cutoff κ.gevrey (r : ℝ) true p y :=
      mixedOutputJet_congr_ball C (fun v hv => ((hGsum _ (hmemU y hy v hv)).2).tsum_eq) word 0
        (Metric.mem_ball_self hρ₀)
    rw [← h2]
    exact h1
  have hFb : ∀ t, ∀ y ∈ U, ‖Fj t y‖ ≤ K₀ * u t / ρ₀ ^ n₀ := fun t y hy =>
    hcauchy _ ρ₀ (u t) hρ₀ (hGv t y hy) (fun v hv => hGb t y hy v hv)
  have hFan : ∀ t, AnalyticOnNhd ℂ (Fj t) U := by
    intro t
    set U' : Set (((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S)) :=
      U ×ˢ Metric.ball 0 ρ₀
    have hU'o : IsOpen U' := hUo.prod Metric.isOpen_ball
    have hF' : AnalyticOnNhd ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
        G t (Ψ q.2 (q.1, fastCoefficientPoint Y q.1.2))) U' := by
      intro q hq
      have hpt : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
          fastCoefficientPoint Y q.1.2) q := by
        have hw : ∀ j : Fin a, q.1.2 ∈ (Y.bounded j).domain := by
          intro j
          have hdom := hboxdom hq.1.2
          exact Set.mem_iInter.mp hdom.2 j
        have hproj : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
            q.1.2) q :=
          AnalyticAt.comp (g := fun p : (Fin P.count → ℂ) × ComplexSpace n => p.2)
            (f := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) => q.1)
            analyticAt_snd analyticAt_fst
        exact AnalyticAt.comp (g := fastCoefficientPoint Y)
          (f := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) => q.1.2)
          (fastCoefficientPoint_analyticAt A hw) hproj
      have hin : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
          (q.2, (q.1, fastCoefficientPoint Y q.1.2))) q :=
        analyticAt_snd.prod (analyticAt_fst.prod hpt)
      have hsh := analyticOnNhd_fastShiftAction g ω (r : ℝ) (q.2, (q.1, fastCoefficientPoint Y q.1.2))
        (Set.mem_univ _)
      have hΨq : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
          Ψ q.2 (q.1, fastCoefficientPoint Y q.1.2)) q :=
        AnalyticAt.comp (g := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × FastActionPoint g =>
          fastShiftAction g ω (r : ℝ) q.1 q.2)
          (f := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
            (q.2, (q.1, fastCoefficientPoint Y q.1.2))) hsh hin
      exact AnalyticAt.comp (g := G t) (hGan t _ (hmemU q.1 hq.1 q.2 hq.2)) hΨq
    have hjet := analyticOnNhd_mixedOutputJet_param C word hU'o hF'
    intro y hy
    have hy' : (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ∈ U' := ⟨hy, Metric.mem_ball_self hρ₀⟩
    exact AnalyticAt.comp (g := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
      mixedOutputJet C (fun v => G t (Ψ v (q.1, fastCoefficientPoint Y q.1.2))) word q.2)
      (f := fun y : (Fin P.count → ℂ) × ComplexSpace n => (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))
      (hjet _ hy') (analyticAt_id.prod analyticAt_const)
  -- the formal side is summable
  have hsumm := fast_recipeJet_summable h g word sign
  set X : ℕ → ComplexOrdinaryGerm b := fun q =>
    (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff (exponentOfCoordinates m e)
  have hZfin : {q | X q ≠ 0}.Finite := hsumm.2 _
  set Z := hZfin.toFinset
  let tOf : ℕ → MixedFastRecipeIndex := fun q =>
    if hq : FastRecipeJetSelected r Q n₀ q then hq.choose else (0, 0, 0, 0)
  have htOf : ∀ q, FastRecipeJetSelected r Q n₀ q →
      mixedFastRecipeNumbering (tOf q) = q / 11 ^ n₀ ∧ (tOf q).1 = r ∧ (tOf q).2.2.2 < Q := by
    intro q hq
    simp only [tOf, dif_pos hq]
    exact hq.choose_spec
  set T := (Z.filter fun q => FastRecipeJetSelected r Q n₀ q).image tOf
  have hpow : 0 < 11 ^ n₀ := by positivity
  have hdivk : ∀ N k, k < 11 ^ n₀ → (11 ^ n₀ * N + k) / 11 ^ n₀ = N := by
    intro N k hk
    rw [Nat.mul_add_div hpow, Nat.div_eq_of_lt hk, add_zero]
  have hterm : ∀ t, t.1 = r ∧ t.2.2.2 < Q → (P.flagEvaluation (Fj t)).coeff (exponentOfCoordinates m e) =
      ∑ q ∈ Finset.range (11 ^ n₀), X (11 ^ n₀ * mixedFastRecipeNumbering t + q) := by
    intro t ht
    have hid := fast_term_identity h g Φ κ word r p sign t ht hs₁ hs₁le
    have hid' : P.flagEvaluation (Fj t) = ∑ q ∈ Finset.range (11 ^ word.length),
        mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign
          (11 ^ word.length * mixedFastRecipeNumbering t + q) := hid
    rw [hid', Hilbert16.Retest.CoefficientArray.coeff_sum]
  have hT : ∀ t ∉ T, (P.flagEvaluation (Fj t)).coeff (exponentOfCoordinates m e) = 0 := by
    intro t htT
    by_cases ht : t.1 = r ∧ t.2.2.2 < Q
    · rw [hterm t ht]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_contra hne
      apply htT
      have hk' : k < 11 ^ n₀ := Finset.mem_range.mp hk
      set q := 11 ^ n₀ * mixedFastRecipeNumbering t + k
      have hsel : FastRecipeJetSelected r Q n₀ q := ⟨t, by rw [hdivk _ _ hk'], ht.1, ht.2⟩
      have hqZ : q ∈ Z := hZfin.mem_toFinset.mpr hne
      have heq : tOf q = t := mixedFastRecipeNumbering_injective (by rw [(htOf q hsel).1, hdivk _ _ hk'])
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqZ, hsel⟩, heq⟩
    · have hz : Fj t = fun _ => 0 := by
        funext y
        have hG0 : G t = fun _ => 0 := by
          funext x
          show fastRecipeSeriesTerm g E r Q t x = 0
          unfold fastRecipeSeriesTerm
          rw [if_neg ht]
        show mixedOutputJet C (fun v => G t (Ψ v (y, fastCoefficientPoint Y y.2))) word 0 = 0
        rw [hG0, mixedOutputJet_zero_fun]
      rw [hz, flagEvaluation_zero_fun]
      rfl
  rw [flagEvaluation_tsum_coeff P Fj _ hs₁ hboxo hbbox hboxdom (hu.mul_left K₀ |>.div_const (ρ₀ ^ n₀))
    hFan (fun t y hy => by simpa [mul_div_assoc] using hFb t y hy) (fun y hy => (hFsum y hy).tsum_eq.symm) e T hT]
  rw [Finset.sum_congr rfl fun t htT => hterm t (by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp htT
    exact ⟨(htOf q (Finset.mem_filter.mp hq).2).2.1, (htOf q (Finset.mem_filter.mp hq).2).2.2⟩)]
  -- reindex the finite sum
  set φ : MixedFastRecipeIndex × ℕ → ℕ := fun x => 11 ^ n₀ * mixedFastRecipeNumbering x.1 + x.2
  have hφinj : Set.InjOn φ ↑(T ×ˢ Finset.range (11 ^ n₀)) := by
    intro x hx y hy hxy
    have hx2 : x.2 < 11 ^ n₀ := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    have hy2 : y.2 < 11 ^ n₀ := Finset.mem_range.mp (Finset.mem_product.mp hy).2
    have h1 : mixedFastRecipeNumbering x.1 = mixedFastRecipeNumbering y.1 := by
      have := congrArg (· / 11 ^ n₀) hxy
      simpa [φ, hdivk _ _ hx2, hdivk _ _ hy2] using this
    have h2 : x.2 = y.2 := by
      have : φ x = φ y := hxy
      simp only [φ, h1] at this
      omega
    exact Prod.ext (mixedFastRecipeNumbering_injective h1) h2
  rw [← Finset.sum_product' (f := fun t k => X (11 ^ n₀ * mixedFastRecipeNumbering t + k)),
    show (∑ x ∈ T ×ˢ Finset.range (11 ^ n₀), X (11 ^ n₀ * mixedFastRecipeNumbering x.1 + x.2)) =
      ∑ x ∈ T ×ˢ Finset.range (11 ^ n₀), X (φ x) from rfl,
    ← Finset.sum_image hφinj]
  symm
  rw [finsum_eq_sum_of_support_subset (s := Z.filter fun q => FastRecipeJetSelected r Q n₀ q)]
  · rw [Finset.sum_congr rfl fun q hq => if_pos (Finset.mem_filter.mp hq).2]
    apply Finset.sum_subset
    · intro q hq
      obtain ⟨hqZ, hsel⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_image.mpr ⟨(tOf q, q % 11 ^ n₀), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hpow)
      · show 11 ^ n₀ * mixedFastRecipeNumbering (tOf q) + q % 11 ^ n₀ = q
        rw [(htOf q hsel).1]
        exact Nat.div_add_mod q (11 ^ n₀)
    · intro q hq hqn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hxT, hxk⟩ := Finset.mem_product.mp hx
      have hk' : x.2 < 11 ^ n₀ := Finset.mem_range.mp hxk
      obtain ⟨q', hq', hq'eq⟩ := Finset.mem_image.mp hxT
      have hsel' := htOf q' (Finset.mem_filter.mp hq').2
      have hsel : FastRecipeJetSelected r Q n₀ (φ x) :=
        ⟨x.1, by simp only [φ]; rw [hdivk _ _ hk'], by rw [← hq'eq]; exact hsel'.2.1,
          by rw [← hq'eq]; exact hsel'.2.2⟩
      by_contra hne
      exact hqn (Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hne, hsel⟩)
  · intro q hq
    rw [Function.mem_support] at hq
    by_cases hsel : FastRecipeJetSelected r Q n₀ q
    · rw [if_pos hsel] at hq
      exact Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hq, hsel⟩
    · rw [if_neg hsel] at hq
      exact absurd rfl hq

end FastAssembly

/-! ### The small-damping values -/

section SmallAssembly

variable {A : PrimitiveFlagMap (.mixed S C) D}

theorem fastClockShift_add (u v : ℂ × ℂ) (c : Fin 2) :
    fastClockShift (v + u) c = fastClockShift v c + fastClockShift u c := by
  unfold fastClockShift
  split_ifs <;> rfl

theorem fastSlotShift_add_gen {d : Fin 2} (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (u v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g ω ν v (fastSlotShift g ω ν u z) = fastSlotShift g ω ν (v + u) z := by
  have hclock := fastClockShift_add u v
  have hD : fastSlotAt g (fastSlotShift g ω ν u z) .shift trivial =
      fastSlotAt g z .shift trivial * Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock d)) := by
    show fastSlotShift g ω ν u z (fastSlotEquiv g ⟨.shift, trivial⟩) = _
    unfold fastSlotShift
    rw [show ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩)).1 = .shift from
      congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply _)]
    rfl
  have hlead : ∀ c, fastSlotAt g (fastSlotShift g ω ν u z) (.leadInverse c) trivial =
      fastSlotAt g z (.leadInverse c) trivial := by
    intro c
    show fastSlotShift g ω ν u z (fastSlotEquiv g ⟨.leadInverse c, trivial⟩) = _
    unfold fastSlotShift
    rw [show ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨.leadInverse c, trivial⟩)).1 = .leadInverse c from
      congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply _)]
    rfl
  funext t
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
    simp only [fastSlotShift, hs, hclock]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  | shift =>
    simp only [fastSlotShift, hs, hclock]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  | shiftNode l =>
    simp only [fastSlotShift, hs, hclock]
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  | shiftOrdinary =>
    have e1 : fastSlotShift g ω ν v (fastSlotShift g ω ν u z) t =
        (fastSlotShift g ω ν u z t + fastClockShift v (otherMixedClock d) *
          fastSlotAt g (fastSlotShift g ω ν u z) .shift trivial) *
          Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d)) := by
      unfold fastSlotShift; rw [hs]
    have e2 : fastSlotShift g ω ν u z t = (z t + fastClockShift u (otherMixedClock d) *
          fastSlotAt g z .shift trivial) * Complex.exp (-(ω : ℂ) * fastClockShift u (otherMixedClock d)) := by
      unfold fastSlotShift; rw [hs]
    have e3 : fastSlotShift g ω ν (v + u) z t = (z t + fastClockShift (v + u) (otherMixedClock d) *
          fastSlotAt g z .shift trivial) *
          Complex.exp (-(ω : ℂ) * fastClockShift (v + u) (otherMixedClock d)) := by
      unfold fastSlotShift; rw [hs]
    rw [e1, e2, e3, hD, hclock,
      show -(ω : ℂ) * (fastClockShift v (otherMixedClock d) + fastClockShift u (otherMixedClock d)) =
        -(ω : ℂ) * fastClockShift u (otherMixedClock d) + -(ω : ℂ) * fastClockShift v (otherMixedClock d) by ring,
      Complex.exp_add]
    ring
  | inverse => simp only [fastSlotShift, hs]
  | thetaNode c l => simp only [fastSlotShift, hs]
  | thetaOrdinary c =>
    have e1 : fastSlotShift g ω ν v (fastSlotShift g ω ν u z) t =
        fastSlotShift g ω ν u z t + fastClockShift v c *
          fastSlotAt g (fastSlotShift g ω ν u z) (.leadInverse c) trivial := by
      unfold fastSlotShift; rw [hs]
    have e2 : fastSlotShift g ω ν u z t = z t + fastClockShift u c * fastSlotAt g z (.leadInverse c) trivial := by
      unfold fastSlotShift; rw [hs]
    have e3 : fastSlotShift g ω ν (v + u) z t =
        z t + fastClockShift (v + u) c * fastSlotAt g z (.leadInverse c) trivial := by
      unfold fastSlotShift; rw [hs]
    rw [e1, e2, e3, hlead, hclock]
    ring
  | leadInverse c => simp only [fastSlotShift, hs]

theorem smallSlotShift_apply_of_ne (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (v : ℂ × ℂ)
    (w : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (ht : ((fastSlotEquiv g).symm t).1 ≠ .charge) :
    smallSlotShift g ν v w t = fastSlotShift g (smallOmega S : ℝ) ν v w t := by
  unfold smallSlotShift
  split
  · next h' => exact absurd h' ht
  · rfl

theorem smallSlotShift_apply_charge (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (v : ℂ × ℂ)
    (w : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (t : Fin (Fintype.card (FastSlotIndex g)))
    (ht : ((fastSlotEquiv g).symm t).1 = .charge) :
    smallSlotShift g ν v w t = w t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
        ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock 0)) := by
  unfold smallSlotShift
  rw [ht]

theorem fastSlotShift_congr {d : Fin 2} (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (v : ℂ × ℂ)
    {w w' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hw : ∀ t, ((fastSlotEquiv g).symm t).1 ≠ .charge → w t = w' t) (t : Fin (Fintype.card (FastSlotIndex g)))
    (ht : ((fastSlotEquiv g).symm t).1 ≠ .charge) :
    fastSlotShift g ω ν v w t = fastSlotShift g ω ν v w' t := by
  have hD : fastSlotAt g w .shift trivial = fastSlotAt g w' .shift trivial := by
    apply hw
    rw [show ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩)).1 = .shift from
      congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply _)]
    simp
  have hl : ∀ c, fastSlotAt g w (.leadInverse c) trivial = fastSlotAt g w' (.leadInverse c) trivial := by
    intro c
    apply hw
    rw [show ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨.leadInverse c, trivial⟩)).1 = .leadInverse c from
      congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply _)]
    simp
  have hwt := hw t ht
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge => exact absurd hs ht
  | shift => simp only [fastSlotShift, hs, hwt]
  | shiftNode l => simp only [fastSlotShift, hs, hwt]
  | shiftOrdinary => simp only [fastSlotShift, hs, hwt, hD]
  | inverse => simp only [fastSlotShift, hs, hwt]
  | thetaNode c l => simp only [fastSlotShift, hs, hwt]
  | thetaOrdinary c => simp only [fastSlotShift, hs, hwt, hl]
  | leadInverse c => simp only [fastSlotShift, hs, hwt]

theorem smallSlotShift_add (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v (smallSlotShift g ν u z) = smallSlotShift g ν (v + u) z := by
  funext t
  by_cases ht : ((fastSlotEquiv g).symm t).1 = .charge
  · rw [smallSlotShift_apply_charge g ν v _ t ht, smallSlotShift_apply_charge g ν u _ t ht,
      smallSlotShift_apply_charge g ν (v + u) _ t ht, fastClockShift_add, fastClockShift_add, mul_assoc,
      ← Complex.exp_add]
    ring_nf
  · rw [smallSlotShift_apply_of_ne g ν v _ t ht, smallSlotShift_apply_of_ne g ν (v + u) _ t ht,
      fastSlotShift_congr g _ ν v (w' := fastSlotShift g (smallOmega S : ℝ) ν u z)
        (fun t' ht' => smallSlotShift_apply_of_ne g ν u z t' ht') t ht,
      fastSlotShift_add_gen]

theorem smallShiftAction_zero (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (x : SmallActionPoint g) :
    smallShiftAction g ν 0 x = x := by
  have h0 : smallSlotShift g ν 0 x.1.1 = x.1.1 := by
    funext t
    by_cases ht : ((fastSlotEquiv g).symm t).1 = .charge
    · rw [smallSlotShift_apply_charge g ν 0 _ t ht]
      simp [fastClockShift]
    · rw [smallSlotShift_apply_of_ne g ν 0 _ t ht, fastSlotShift_zero]
  unfold smallShiftAction
  rw [Prod.fst_zero, h0, Prod.snd_zero, add_zero]

theorem smallShiftAction_add (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (u v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (x : SmallActionPoint g) :
    smallShiftAction g ν v (smallShiftAction g ν u x) = smallShiftAction g ν (v + u) x := by
  unfold smallShiftAction
  simp only [Prod.fst_add, Prod.snd_add, smallSlotShift_add, add_assoc, add_comm u.2 v.2]

theorem smallShiftAction_continuousAt (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (x : SmallActionPoint g)
    (v₀ : (ℂ × ℂ) × MixedCoefficientPoint S) : ContinuousAt (fun v => smallShiftAction g ν v x) v₀ := by
  have h := (analyticOnNhd_smallShiftAction g ν (v₀, x) (Set.mem_univ _)).continuousAt
  have hf : ContinuousAt (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (v, x)) v₀ :=
    continuousAt_id.prodMk continuousAt_const
  exact ContinuousAt.comp (g := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × SmallActionPoint g =>
    smallShiftAction g ν q.1 q.2) (f := fun v => (v, x)) h hf

theorem small_regime_order_lt (g : MixedUnbalancedGeometry A 0) : (mixedRegime A).order = .lt := by
  have hlead : ∀ j : Fin 2, leadIndex (clockCoefficient (A.clockExpression j)) =
      ((g.leadingNode j : Fin m) : WithTop (Fin m)) := by
    intro j
    rw [g.primary_eq j]
    exact fastTerminal_leadIndex_of_first' _ _ (g.leading_pos j).ne' (g.leading_before j)
  have hother : otherMixedClock 0 = 1 := by decide
  have hdom := g.dominant_earlier
  rw [hother] at hdom
  unfold mixedRegime
  show compare (leadIndex (clockCoefficient (A.clockExpression 0)))
    (leadIndex (clockCoefficient (A.clockExpression 1))) = Ordering.lt
  rw [hlead 0, hlead 1]
  exact compare_lt_iff_lt.mpr (WithTop.coe_lt_coe.mpr hdom)

theorem mixedSeparatedNumbering_injective : Function.Injective (mixedSeparatedNumbering S 0) :=
  (Countable.exists_injective_nat (MixedSeparatedIndex S 0)).choose_spec

theorem mixedSeparatedRecipe_at_numbering (C : MixedCertificate K S) (i : MixedSeparatedIndex S 0) (sign : Bool) :
    (mixedSeparatedRecipe C 0).coefficient sign (mixedSeparatedNumbering S 0 i) = mixedSeparatedCoefficientFun C 0 i ∧
      (mixedSeparatedRecipe C 0).monomial sign (mixedSeparatedNumbering S 0 i) = mixedSeparatedMonomial 0 i := by
  classical
  have hex : ∃ i', mixedSeparatedNumbering S 0 i' = mixedSeparatedNumbering S 0 i := ⟨i, rfl⟩
  have hch : hex.choose = i := mixedSeparatedNumbering_injective hex.choose_spec
  refine ⟨?_, ?_⟩
  · simp only [mixedSeparatedRecipe]
    rw [dif_pos hex, hch]
  · simp only [mixedSeparatedRecipe]
    rw [dif_pos hex, hch]

/-- The open set of points where the shift rules of the small slot terms hold. -/
def smallRuleSet (g : MixedUnbalancedGeometry A 0) (O : Set (MixedCoefficientPoint S)) : Set (SmallActionPoint g) :=
  {x | x.2 ∈ O ∧ 1 + smallTheta g 0 x.1.1 ≠ 0 ∧ 1 + smallTheta g 1 x.1.1 ≠ 0}

theorem isOpen_smallRuleSet (g : MixedUnbalancedGeometry A 0) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) :
    IsOpen (smallRuleSet g O) := by
  have hc : ∀ c, Continuous fun x : SmallActionPoint g => 1 + smallTheta g c x.1.1 := by
    intro c
    simp only [smallTheta]
    fun_prop
  exact (hO.preimage continuous_snd).inter ((isOpen_ne_fun (hc 0) continuous_const).inter
    (isOpen_ne_fun (hc 1) continuous_const))

/-- The admissible small slot terms for the `D`-power `N` and the lead power `P`. -/
def SmallSlotAdmissible (O : Set (MixedCoefficientPoint S)) (N P : ℕ)
    (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers) : Prop :=
  AnalyticOnNhd ℂ s.1 O ∧ ((s.2.shift = N ∧ s.2.clock + s.2.lead = P) ∨ ∀ pt ∈ O, s.1 pt = 0)

theorem smallSlot_actionJet_eq (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ)
    (charge : Bool) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) (N P : ℕ)
    (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers) (hs : SmallSlotAdmissible O N P s) (w : List (Fin a)) :
    (∀ s' ∈ termListJet C (smallSlotStep (smallOmega S : ℝ) (fastChargeWeight ν)
        ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) charge) w [s], SmallSlotAdmissible O N P s') ∧
      ∀ x ∈ smallRuleSet g O, actionJet C (smallShiftAction g ν) (smallSlotTerm g E charge s) w x =
        termListFun (smallSlotTerm g E charge) (termListJet C (smallSlotStep (smallOmega S : ℝ) (fastChargeWeight ν)
          ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) charge) w [s]) x := by
  have hfun : smallSlotTerm g E charge s = termListFun (smallSlotTerm g E charge) [s] := by
    funext x
    simp [termListFun]
  rw [hfun]
  refine actionJet_termListFun C (smallShiftAction g ν) (smallSlotTerm g E charge)
    (smallSlotStep (smallOmega S : ℝ) (fastChargeWeight ν) ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ))
      charge) (isOpen_smallRuleSet g hO)
    (fun x _ => smallShiftAction_continuousAt g ν x 0) (smallShiftAction_zero g ν)
    (SmallSlotAdmissible O N P) ?_ ?_ w [s] (by simpa using hs)
  · intro s' hs' x hx d
    exact smallSlotTerm_shift_fderiv g E ν charge s' x ((hs'.1 x.2 hx.1).differentiableAt) hx.2.1 hx.2.2 d
  · intro s' hs' d s'' hs''
    exact (smallSlotStep_classes_equiv _ _ _ charge N P d hO s' hs'.1 hs'.2).1 s'' hs''

theorem smallSlotClassList_jet_equiv (ω χ σω : ℝ) (charge : Bool) {O : Set (MixedCoefficientPoint S)}
    (hO : IsOpen O) (N P : ℕ) (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers)
    (hs : SmallSlotAdmissible O N P s) (w : List (Fin a)) :
    (∀ s' ∈ termListJet C (smallSlotStep ω χ σω charge) w [s], SmallSlotAdmissible O N P s') ∧
      ClockClassEquiv O (smallSlotClassList (termListJet C (smallSlotStep ω χ σω charge) w [s]))
        (clockClassJet C (if charge then χ else 0, ω * (N : ℝ) - (if charge then σω else 0)) w
          [(s.1, smallSlotPowersClass s.2)]) := by
  induction w with
  | nil =>
    refine ⟨by simpa [termListJet] using hs, ?_⟩
    intro κ pt _
    rfl
  | cons j w ih =>
    obtain ⟨hadm, heq⟩ := ih
    set d := mixedDirection (C.layout (Pi.single j 1))
    have hadm' : ∀ s' ∈ termListJet C (smallSlotStep ω χ σω charge) (j :: w) [s], SmallSlotAdmissible O N P s' := by
      intro s' hs'
      simp only [termListJet, List.mem_flatMap] at hs'
      obtain ⟨s₀, hs₀, hs'⟩ := hs'
      exact (smallSlotStep_classes_equiv ω χ σω charge N P d hO s₀ (hadm s₀ hs₀).1 (hadm s₀ hs₀).2).1 s' hs'
    refine ⟨hadm', ?_⟩
    have h1 : ClockClassEquiv O (smallSlotClassList (termListJet C (smallSlotStep ω χ σω charge) (j :: w) [s]))
        ((smallSlotClassList (termListJet C (smallSlotStep ω χ σω charge) w [s])).flatMap
          (clockClassStep (if charge then χ else 0, ω * (N : ℝ) - (if charge then σω else 0)) d)) := by
      show ClockClassEquiv O (((termListJet C (smallSlotStep ω χ σω charge) w [s]).flatMap
          (smallSlotStep ω χ σω charge d)).map fun s => (s.1, smallSlotPowersClass s.2)) _
      rw [List.map_flatMap]
      unfold smallSlotClassList
      rw [List.flatMap_map]
      exact ClockClassEquiv.flatMap _ _ _ fun s₀ hs₀ =>
        (smallSlotStep_classes_equiv ω χ σω charge N P d hO s₀ (hadm s₀ hs₀).1 (hadm s₀ hs₀).2).2
    have han : ClockClassAnalytic O (smallSlotClassList (termListJet C (smallSlotStep ω χ σω charge) w [s])) := by
      intro s' hs'
      simp only [smallSlotClassList, List.mem_map] at hs'
      obtain ⟨s₀, hs₀, rfl⟩ := hs'
      exact (hadm s₀ hs₀).1
    have hsingle : ClockClassAnalytic O [(s.1, smallSlotPowersClass s.2)] := by
      intro s' hs'
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact hs.1
    exact h1.trans (clockClassStep_flatMap_equiv _ d hO han (clockClassJet_analytic C _ hO w hsingle) heq).2

/-- **Slot side, small damping.** The flag evaluation of the jet of an admissible small slot term along the shift
action is the flag value of the class jet of the term. -/
theorem smallSlotTerm_jet_flagEvaluation (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (charge : Bool)
    (hcharge : charge = true → ν ≠ 0) {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (hbO : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) ∈ O)
    {ρ : ℝ} {V : Set (ComplexSpace n)} (hρ : 0 < ρ) (hV : IsOpen V) (hbV : complexify b ∈ V)
    (hVdom : V ⊆ (fastChartData A).ordinaryDomain) (hVO : ∀ w ∈ V, fastCoefficientPoint (fastChartData A) w ∈ O)
    (hθ : ∀ y ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) ρ ×ˢ V,
      1 + smallTheta g 0 y.1 ≠ 0 ∧ 1 + smallTheta g 1 y.1 ≠ 0)
    (hφ : ContinuousAt (mixedBoundedPoint A) b) (hφb : mixedBoundedPoint A b ∈ O)
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
      AnalyticAt ℝ (fun t => f (mixedBoundedPoint A t)) b)
    (N : ℕ) (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers)
    (hs : SmallSlotAdmissible O N (if charge then smallLeadPower S ν else 0) s) (w : List (Fin a)) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => actionJet C (smallShiftAction g ν) (smallSlotTerm g (fastExtension D) charge s) w
          (y, fastCoefficientPoint (fastChartData A) y.2)) =
      clockClassEval A (mixedBoundedPoint A) (if charge then ν else 0,
          (smallOmega S : ℝ) * (N : ℝ) - (if charge then (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) else 0))
        (clockClassJet C (if charge then ν else 0,
          (smallOmega S : ℝ) * (N : ℝ) - (if charge then (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) else 0))
          w [(s.1, smallSlotPowersClass s.2)]) := by
  set E := fastExtension D
  set Y := fastChartData A
  set P := smallBasePres g Y ν hν
  set ω : ℝ := (smallOmega S : ℝ)
  set σω : ℝ := (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)
  set ρc : ℝ × ℝ := (if charge then ν else 0, ω * (N : ℝ) - (if charge then σω else 0))
  have hχ : (if charge then fastChargeWeight ν else 0) = if charge then ν else 0 := by
    cases charge with
    | false => rfl
    | true => simp [fastChargeWeight, hcharge rfl]
  obtain ⟨hadm, hjet⟩ := smallSlot_actionJet_eq (C := C) g E ν charge hO N _ s hs w
  set Lw := termListJet C (smallSlotStep ω (fastChargeWeight ν) σω charge) w [s]
  have hball : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, (y, fastCoefficientPoint Y y.2) ∈ smallRuleSet g O :=
    fun y hy => ⟨hVO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  have h1 : P.flagEvaluation (fun y => actionJet C (smallShiftAction g ν) (smallSlotTerm g E charge s) w
      (y, fastCoefficientPoint Y y.2)) =
      P.flagEvaluation (fun y => (Lw.map fun s' => smallSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2)).sum) :=
    flagEvaluation_congr_ball P hρ hV hbV fun y hy => hjet _ (hball y hy)
  have hanalytic : ∀ s' ∈ Lw, AnalyticOnNhd ℂ (fun y => smallSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2))
      (Metric.ball 0 ρ ×ˢ V) := by
    intro s' hs' y hy
    exact smallSlotTerm_analyticOnNhd g charge s' (hadm s' hs').1 y
      ⟨hVdom hy.2, hVO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  rw [h1, flagEvaluation_list_sum P Lw _ hρ hV hbV hanalytic]
  have hnear : ∀ᶠ t in 𝓝 b, mixedBoundedPoint A t ∈ O := hφ.preimage_mem_nhds (hO.mem_nhds hφb)
  have hterm : ∀ s' ∈ Lw, P.flagEvaluation (fun y => smallSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2)) =
      flagConstant m (fun t => s'.1 (mixedBoundedPoint A t)) * clockClassArray A ρc (smallSlotPowersClass s'.2) := by
    intro s' hs'
    rcases (hadm s' hs').2 with ⟨hN', hP'⟩ | hz
    · rw [smallSlotTerm_flagEvaluation g ν hν charge hcharge hO hbO s' (hadm s' hs').1 hP', hN']
    · have h0 : flagConstant (b := b) m (fun t => s'.1 (mixedBoundedPoint A t)) = 0 := by
        apply flagConstant_zero_of_eventually
        filter_upwards [hnear] with t ht
        exact hz _ ht
      have h0' : P.flagEvaluation (fun y => smallSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2)) = 0 := by
        have hz' : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V,
            smallSlotTerm g E charge s' (y, fastCoefficientPoint Y y.2) = (fun _ => (0 : ℂ)) y := by
          intro y hy
          simp only [smallSlotTerm, hz _ (hVO y.2 hy.2), zero_mul]
        rw [flagEvaluation_congr_ball P hρ hV hbV hz', flagEvaluation_zero_fun]
      rw [h0', h0, zero_mul]
  refine (congrArg List.sum (List.map_congr_left hterm)).trans ?_
  have hlist : (Lw.map fun s' => flagConstant (b := b) m (fun t => s'.1 (mixedBoundedPoint A t)) *
      clockClassArray A ρc (smallSlotPowersClass s'.2)).sum =
      clockClassEval A (mixedBoundedPoint A) ρc (smallSlotClassList Lw) := by
    unfold clockClassEval smallSlotClassList
    rw [List.map_map]
    rfl
  refine hlist.trans ?_
  obtain ⟨-, heq⟩ := smallSlotClassList_jet_equiv (C := C) ω (fastChargeWeight ν) σω charge hO N _ s hs w
  rw [hχ] at heq
  have han : ClockClassAnalytic O (smallSlotClassList Lw) := by
    intro s' hs'
    simp only [smallSlotClassList, List.mem_map] at hs'
    obtain ⟨s₀, hs₀, rfl⟩ := hs'
    exact (hadm s₀ hs₀).1
  have hsingle : ClockClassAnalytic O [(s.1, smallSlotPowersClass s.2)] := by
    intro s' hs'
    simp only [List.mem_singleton] at hs'
    subst hs'
    exact hs.1
  exact clockClassEval_equiv A ρc hO hφ hφb hφa han (clockClassJet_analytic C ρc hO w hsingle) heq

theorem isOpen_smallSeriesCoefficientRoom (G : MixedTreeCoefficients S) : IsOpen (smallSeriesCoefficientRoom G) :=
  isOpen_mixedCoefficientBox S _ _ _

theorem smallCoefficientRoom_sub_series (G : MixedTreeCoefficients S) :
    smallCoefficientRoom G ⊆ smallSeriesCoefficientRoom G := by
  have hc : 0 < mixedContourBase (mixedRoomData S) := lt_of_lt_of_le one_pos (one_le_mixedContourBase _)
  have hmono : ∀ r : ℝ, 0 < r → 2 * r / (128 * mixedContourBase (mixedRoomData S)) ≤
      2 * r / (64 * mixedContourBase (mixedRoomData S)) := by
    intro r hr
    apply div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  intro x hx
  simp only [smallCoefficientRoom, smallSeriesCoefficientRoom, mixedSmallCoefficientRoom, mixedCoefficientBox,
    Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨h1.trans_le (hmono _ G.amplitude_positive), h2.trans_le (hmono _ G.amplitude_positive),
    h3.trans_le (hmono _ G.input_positive), h4.trans_le (hmono _ G.parameter_positive)⟩

theorem smallBox_props (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) :
    IsOpen κ.box ∧ complexify b ∈ κ.box ∧ κ.box ⊆ (fastChartData A).ordinaryDomain ∧
      ∀ w ∈ κ.box, fastCoefficientPoint (fastChartData A) w ∈ smallSeriesCoefficientRoom G := by
  have hball : κ.box ⊆ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) := by
    intro w hw
    have h1 := κ.box_inner hw
    rw [Metric.mem_ball] at h1 ⊢
    have := κ.radius_pos
    linarith
  refine ⟨κ.box_open, κ.germ_mem_box, ?_, ?_⟩
  · intro w hw
    apply κ.ball_inside
    have h1 := hball hw
    rw [Metric.mem_ball] at h1 ⊢
    have := κ.radius_pos
    linarith
  · intro w hw
    exact smallCoefficientRoom_sub_series G (κ.coefficient_cover w (hball hw))

theorem small_one_add_theta_ne (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (c : Fin 2) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ < 2 * κ.slot) : 1 + smallTheta g c z ≠ 0 := by
  have hsum : ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ := by
    rw [← Equiv.sum_comp (fastSlotEquiv g)]
    simp only [Equiv.symm_apply_apply]
  have hcoef : κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤ 1 / 8 := by
    have h1 := κ.slot_small
    have h2 : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
        1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
      have : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
          ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
        apply Finset.sum_le_sum
        intro s _
        rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
        · linarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
        · linarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
      linarith
    calc κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖
        ≤ κ.slot * (1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) :=
          mul_le_mul_of_nonneg_left h2 κ.slot_pos.le
      _ ≤ 1 / 8 := h1
  have hbound : ‖smallTheta g c z‖ ≤ 1 / 4 := by
    unfold smallTheta
    calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖
        ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (2 * κ.slot) := by
          apply Finset.sum_le_sum
          intro t _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hz t).le (norm_nonneg _)
      _ = 2 * (κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) := by
          rw [← Finset.sum_mul, hsum]
          ring
      _ ≤ 1 / 4 := by linarith
  intro h0
  have : smallTheta g c z = -1 := by linear_combination h0
  rw [this] at hbound
  norm_num at hbound

/-- **Term identity, small damping.** For a slot term whose coefficient and clock data match a term of the separated
recipe at slope `0`, the flag evaluation of its word jet is the sum of the terms of the recipe jet coming from that
term. -/
theorem small_slot_identity (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (sign : Bool) (charge : Bool)
    (hcharge : charge = true → ν ≠ 0) (c : MixedCoefficientPoint S → ℂ)
    (hc : AnalyticOnNhd ℂ c (smallSeriesCoefficientRoom G)) (α : SmallSlotPowers)
    (hP : α.clock + α.lead = if charge then smallLeadPower S ν else 0) (Nn : ℕ)
    (hcoef : ∀ (xb : Space a) (oL oW : ℝ), mixedKernelPoint C xb ∈ smallSeriesCoefficientRoom G →
      (mixedSeparatedRecipe C 0).coefficient sign Nn xb oL oW = c (mixedKernelPoint C xb))
    (hslope : ((mixedSeparatedRecipe C 0).monomial sign Nn).slope = 0)
    (hrate0 : ((mixedSeparatedRecipe C 0).monomial sign Nn).rate 0 = if charge then ν else 0)
    (hrate1 : ((mixedSeparatedRecipe C 0).monomial sign Nn).rate 1 = (smallOmega S : ℝ) * (α.shift : ℝ) -
      (if charge then (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) else 0))
    (hclass : smallSlotPowersClass α = mixedMonomialClass ((mixedSeparatedRecipe C 0).monomial sign Nn))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀le : s₀ ≤ 2 * κ.slot) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => mixedOutputJet C (fun v => smallSlotTerm g (fastExtension D) charge (c, α)
          (smallShiftAction g ν v (y, fastCoefficientPoint (fastChartData A) y.2))) word 0) =
      ∑ q ∈ Finset.range (11 ^ word.length),
        mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign (11 ^ word.length * Nn + q) := by
  set E := fastExtension D
  set Y := fastChartData A
  set P := smallBasePres g Y ν hν
  set O := smallSeriesCoefficientRoom G
  have hO : IsOpen O := isOpen_smallSeriesCoefficientRoom G
  obtain ⟨hboxo, hbbox, hboxdom, hboxO⟩ := smallBox_props (b := b) g κ
  have hbO : fastCoefficientPoint Y (fun j => (b j : ℂ)) ∈ O := hboxO _ hbbox
  obtain ⟨hφ, hφb, hφa⟩ := mixedBoundedPoint_props A hO hbO
  have hL : IsUnit (formalClock D (A.clockExpression 0)) :=
    (primary_formalClock_unit A 0 (g.primary_eq 0)).1
  have hW : IsUnit (formalClock D (A.clockExpression 1)) :=
    (primary_formalClock_unit A 1 (g.primary_eq 1)).1
  have hrecipe := recipeJet_terms_eq_classEval A (mixedSeparatedRecipe C 0) sign Nn hO c hc
    hcoef hslope hL hW hφ hφb hφa word
  rw [hrecipe]
  have hjetfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n => mixedOutputJet C (fun v =>
      smallSlotTerm g E charge (c, α) (smallShiftAction g ν v (y, fastCoefficientPoint Y y.2))) word 0) =
      fun y : (Fin P.count → ℂ) × ComplexSpace n => actionJet C (smallShiftAction g ν)
        (smallSlotTerm g E charge (c, α)) word (y, fastCoefficientPoint Y y.2) := by
    funext y
    rw [mixedOutputJet_action_eq C (smallShiftAction g ν) (smallShiftAction_add g ν), smallShiftAction_zero]
  refine (congrArg (fun F : (Fin P.count → ℂ) × ComplexSpace n → ℂ => P.flagEvaluation F) hjetfun).trans ?_
  have hθ : ∀ y ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) s₀ ×ˢ κ.box,
      1 + smallTheta g 0 y.1 ≠ 0 ∧ 1 + smallTheta g 1 y.1 ≠ 0 := by
    intro y hy
    have hz : ∀ t, ‖y.1 t‖ < 2 * κ.slot := fun t =>
      lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y.1 t) (by simpa using hy.1)) hs₀le
    exact ⟨small_one_add_theta_ne g κ 0 y.1 hz, small_one_add_theta_ne g κ 1 y.1 hz⟩
  have hadm : SmallSlotAdmissible O α.shift (if charge then smallLeadPower S ν else 0) (c, α) :=
    ⟨hc, Or.inl ⟨rfl, hP⟩⟩
  rw [smallSlotTerm_jet_flagEvaluation g ν hν charge hcharge hO hbO hs₀ hboxo hbbox hboxdom hboxO hθ hφ hφb hφa
    α.shift (c, α) hadm word]
  rw [hrate0, hrate1]
  exact congrArg _ (by rw [hclass])

theorem mixedRateDenominator_pos (S : MixedSpec) : 0 < mixedRateDenominator S := by
  unfold mixedRateDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
    (Finset.prod_pos fun j _ => Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)

theorem smallOmega_real (S : MixedSpec) : (smallOmega S : ℝ) = 1 / (mixedRateDenominator S : ℝ) := by
  unfold smallOmega
  push_cast
  rfl

theorem smallOmega_mul_den (S : MixedSpec) : (smallOmega S : ℝ) * (mixedRateDenominator S : ℝ) = 1 := by
  rw [smallOmega_real]
  have : (mixedRateDenominator S : ℝ) ≠ 0 := by exact_mod_cast (mixedRateDenominator_pos S).ne'
  field_simp

theorem mixedSmallSlopeShift_zero (S : MixedSpec) : mixedSmallSlopeShift S 0 = 0 := by
  simp [mixedSmallSlopeShift]

theorem mixedSmallInverseShift_zero (S : MixedSpec) : mixedSmallInverseShift S 0 = 0 := by
  simp [mixedSmallInverseShift]

theorem mixedSmallClusterBound_zero (S : MixedSpec) : mixedSmallClusterBound S 0 = 1 := by
  simp [mixedSmallClusterBound]

theorem smallLeadPower_zero (S : MixedSpec) : smallLeadPower S 0 = 0 := by
  simp [smallLeadPower, mixedSmallClusterBound_zero, mixedSmallInverseShift_zero]

theorem mixedSmallSlopeIndex_real (S : MixedSpec) (ν : ℝ) (m' : ℕ) :
    ((mixedSmallSlopeIndex S ν m' : ℚ) : ℝ) =
      (smallOmega S : ℝ) * (m' : ℝ) - (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) := by
  rw [smallOmega_real]
  unfold mixedSmallSlopeIndex
  push_cast
  ring

theorem mixedTreeSeparatedSum_eq_zero_of_not_mem {ν : ℝ} (hν : ν ∉ mixedTreeChargeSet S 0) (B : ℚ) (l : ℕ) (e : ℤ)
    (x : MixedCoefficientPoint S) : mixedTreeSeparatedSum (S := S) 0 ν B l e x = 0 := by
  classical
  unfold mixedTreeSeparatedSum
  refine (tsum_congr fun T => ?_).trans tsum_zero
  rw [if_neg]
  exact fun hT => hν ⟨T, hT⟩

/-- The terms of the small-damping series that carry a recipe term. -/
def smallSeriesActive (S : MixedSpec) (ν : ℝ) (Q : ℕ) : Option (ℕ × ℕ × ℕ) → Prop
  | none => ν = 0
  | some (l, q, _) => l < mixedSmallClusterBound S ν ∧ q ≤ Q ∧ ν ∈ mixedTreeChargeSet S 0

open Classical in
/-- The separated recipe index of a term of the small-damping series. -/
def smallSeriesRecipeIndex (S : MixedSpec) (ν : ℝ) : Option (ℕ × ℕ × ℕ) → MixedSeparatedIndex S 0
  | none => none
  | some (l, q, m') => if h : ν ∈ mixedTreeChargeSet S 0 then
      some ⟨⟨ν, h⟩, mixedSmallSlopeIndex S ν m', l, mixedSmallInverseIndex S ν q⟩ else none

theorem smallRecipeJetSelected_iff (ν : ℝ) (Q len q : ℕ) :
    SmallRecipeJetSelected S ν Q len q ↔ ∃ j, smallSeriesActive S ν Q j ∧
      mixedSeparatedNumbering S 0 (smallSeriesRecipeIndex S ν j) = q / 11 ^ len := by
  constructor
  · rintro ⟨i, hi, hsel⟩
    rcases i with _ | ⟨⟨ν', hν'⟩, B, l, e⟩
    · exact ⟨none, hsel, hi⟩
    · obtain ⟨hνν, hl, he0, heQ, m', hB⟩ := hsel
      simp only at hνν
      subst hνν
      refine ⟨some (l, (e + (mixedSmallInverseShift S ν' : ℤ)).toNat, m'), ⟨hl, heQ, hν'⟩, ?_⟩
      rw [← hi]
      congr 1
      simp only [smallSeriesRecipeIndex, dif_pos hν', hB, mixedSmallInverseIndex, Int.toNat_of_nonneg he0,
        add_sub_cancel_right]
  · rintro ⟨j, hj, hnum⟩
    rcases j with _ | ⟨l, q', m'⟩
    · exact ⟨none, hnum, hj⟩
    · obtain ⟨hl, hq, hT⟩ := hj
      refine ⟨some ⟨⟨ν, hT⟩, mixedSmallSlopeIndex S ν m', l, mixedSmallInverseIndex S ν q'⟩, ?_, ?_⟩
      · rw [← hnum]
        simp only [smallSeriesRecipeIndex, dif_pos hT]
      · refine ⟨rfl, hl, ?_, ?_, m', rfl⟩
        · simp [mixedSmallInverseIndex]
        · simpa [mixedSmallInverseIndex] using hq

theorem smallSeriesRecipeIndex_injOn {G : MixedTreeCoefficients S} (I : MixedSmallInputs G) (ν : ℝ) (Q : ℕ)
    {j₁ j₂ : Option (ℕ × ℕ × ℕ)} (h₁ : smallSeriesActive S ν Q j₁) (h₂ : smallSeriesActive S ν Q j₂)
    (h : mixedSeparatedNumbering S 0 (smallSeriesRecipeIndex S ν j₁) =
      mixedSeparatedNumbering S 0 (smallSeriesRecipeIndex S ν j₂)) : j₁ = j₂ := by
  have h' := mixedSeparatedNumbering_injective h
  rcases j₁ with _ | ⟨l₁, q₁, m₁⟩ <;> rcases j₂ with _ | ⟨l₂, q₂, m₂⟩
  · rfl
  · simp only [smallSeriesRecipeIndex, dif_pos h₂.2.2] at h'
    exact absurd h' (by simp)
  · simp only [smallSeriesRecipeIndex, dif_pos h₁.2.2] at h'
    exact absurd h' (by simp)
  · simp only [smallSeriesRecipeIndex, dif_pos h₁.2.2, dif_pos h₂.2.2, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, hB, hl, he⟩ := h'
    have hm : m₁ = m₂ := I.charges.index_injective ν hB
    have hq : q₁ = q₂ := by
      simp only [mixedSmallInverseIndex] at he
      omega
    rw [hl, hq, hm]

theorem smallSeriesTerm_eq_zero_of_not_active (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (ν : ℝ) (Q : ℕ) (j : Option (ℕ × ℕ × ℕ)) (hj : ¬ smallSeriesActive S ν Q j) :
    smallSeriesTerm g E ν Q j = fun _ => 0 := by
  funext x
  rcases j with _ | ⟨l, q, m'⟩
  · simp only [smallSeriesActive] at hj
    simp [smallSeriesTerm, smallFreeTerm, hj]
  · simp only [smallSeriesActive, not_and_or] at hj
    dsimp only [smallSeriesTerm]
    by_cases hsel : l < mixedSmallClusterBound S ν ∧ q ≤ Q
    · rw [if_pos hsel]
      have hT : ν ∉ mixedTreeChargeSet S 0 := by
        rcases hj with h | h | h
        · exact absurd hsel.1 h
        · exact absurd hsel.2 h
        · exact h
      rw [mixedTreeSeparatedSum_eq_zero_of_not_mem hT]
      ring
    · rw [if_neg hsel]

end SmallAssembly

section SmallAssembly2

variable {A : PrimitiveFlagMap (.mixed S C) D}

/-- The charge flag of a term of the small-damping series: the free term carries no charge argument. -/
def smallSeriesSlotCharge (ν : ℝ) : Option (ℕ × ℕ × ℕ) → Bool
  | none => false
  | some _ => decide (ν ≠ 0)

/-- The coefficient and the slot powers of a term of the small-damping series. -/
def smallSeriesSlotData (S : MixedSpec) (ν : ℝ) :
    Option (ℕ × ℕ × ℕ) → (MixedCoefficientPoint S → ℂ) × SmallSlotPowers
  | none => (fun pt => pt.2.2.1, ⟨if S.damped then mixedRateDenominator S else 0, 0, 0, 0, 0, 0⟩)
  | some (l, q, m') => (mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l
        (mixedSmallInverseIndex S ν q),
      ⟨m', l + mixedSmallInverseShift S ν, smallLeadPower S ν - (l + mixedSmallInverseShift S ν),
        mixedSmallInverseShift S ν, q, 0⟩)

theorem smallClockPrefactor_eq (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (l : ℕ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallClockPrefactor g ν l z = smallClockSlot g 0 z ^ (l + mixedSmallInverseShift S ν) *
      fastSlotAt g z (.leadInverse 0) trivial ^ (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
      smallInvWSlot g z ^ mixedSmallInverseShift S ν := rfl

theorem smallChargeFactor_eq (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallChargeFactor g ν z = if decide (ν ≠ 0) = true then fastSlotAt g z .charge trivial else 1 := by
  unfold smallChargeFactor
  by_cases h0 : ν = 0 <;> simp [h0]

theorem smallSeriesTerm_eq_slotTerm (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ) (Q : ℕ)
    (j : Option (ℕ × ℕ × ℕ)) (hj : smallSeriesActive S ν Q j) :
    smallSeriesTerm g E ν Q j = smallSlotTerm g E (smallSeriesSlotCharge ν j) (smallSeriesSlotData S ν j) := by
  funext x
  rcases j with _ | ⟨l, q, m'⟩
  · simp only [smallSeriesActive] at hj
    simp only [smallSeriesTerm, smallSlotTerm, smallSeriesSlotCharge, smallSeriesSlotData, smallFreeTerm, hj,
      if_true]
    cases S.damped <;> simp [mul_comm]
  · obtain ⟨hl, hq, -⟩ := hj
    simp only [smallSeriesTerm, smallSlotTerm, smallSeriesSlotCharge, smallSeriesSlotData, if_pos (And.intro hl hq),
      smallClockPrefactor_eq, smallChargeFactor_eq]
    by_cases h0 : ν = 0 <;>
      simp only [decide_eq_true_eq, h0, ne_eq, eq_self_iff_true, not_true_eq_false, not_false_eq_true, ite_true,
        ite_false, one_mul, mul_one] <;> ring

theorem smallSeriesSlotData_analytic {G : MixedTreeCoefficients S} (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Option (ℕ × ℕ × ℕ)) :
    AnalyticOnNhd ℂ (smallSeriesSlotData S ν j).1 (smallSeriesCoefficientRoom G) := by
  rcases j with _ | ⟨l, q, m'⟩
  · intro x _
    exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  · exact smallSeparatedSum_analyticOnNhd G I ν hν l _ m'

theorem smallSeriesSlotData_lead (ν : ℝ) (Q : ℕ) (j : Option (ℕ × ℕ × ℕ)) (hj : smallSeriesActive S ν Q j) :
    (smallSeriesSlotData S ν j).2.clock + (smallSeriesSlotData S ν j).2.lead =
      if smallSeriesSlotCharge ν j then smallLeadPower S ν else 0 := by
  rcases j with _ | ⟨l, q, m'⟩
  · rfl
  · obtain ⟨hl, -, -⟩ := hj
    simp only [smallSeriesSlotData, smallSeriesSlotCharge]
    have hle : l + mixedSmallInverseShift S ν ≤ smallLeadPower S ν := by
      unfold smallLeadPower
      omega
    by_cases h0 : ν = 0
    · subst h0
      have hl0 : l = 0 := by rw [mixedSmallClusterBound_zero] at hl; omega
      simp [hl0, mixedSmallInverseShift_zero, smallLeadPower_zero]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, if_true]
      omega

/-- **Term identity, small damping.** For an active term of the small-damping series, the flag evaluation of the word
jet of the term is the sum of the terms of the recipe jet coming from the matching separated recipe term. -/
theorem small_term_identity (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (sign : Bool) (Q : ℕ)
    (j : Option (ℕ × ℕ × ℕ)) (hj : smallSeriesActive S ν Q j) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀le : s₀ ≤ 2 * κ.slot) :
    (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (fun y => mixedOutputJet C (fun v => smallSeriesTerm g (fastExtension D) ν Q j
          (smallShiftAction g ν v (y, fastCoefficientPoint (fastChartData A) y.2))) word 0) =
      ∑ q ∈ Finset.range (11 ^ word.length),
        mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign
          (11 ^ word.length * mixedSeparatedNumbering S 0 (smallSeriesRecipeIndex S ν j) + q) := by
  rw [smallSeriesTerm_eq_slotTerm g (fastExtension D) ν Q j hj]
  obtain ⟨hcoef0, hmon0⟩ := mixedSeparatedRecipe_at_numbering C (smallSeriesRecipeIndex S ν j) sign
  have hcharge : smallSeriesSlotCharge ν j = true → ν ≠ 0 := by
    rcases j with _ | _
    · intro h; exact absurd h (by simp [smallSeriesSlotCharge])
    · intro h; simpa [smallSeriesSlotCharge] using h
  refine small_slot_identity g κ word ν hν sign (smallSeriesSlotCharge ν j) hcharge (smallSeriesSlotData S ν j).1
    (smallSeriesSlotData_analytic I ν hν j) (smallSeriesSlotData S ν j).2 (smallSeriesSlotData_lead ν Q j hj) _
    ?_ ?_ ?_ ?_ ?_ hs₀ hs₀le
  · intro xb oL oW _
    rw [hcoef0]
    rcases j with _ | ⟨l, q, m'⟩
    · rfl
    · simp only [smallSeriesRecipeIndex, dif_pos hj.2.2]
      rfl
  · rw [hmon0]
    rcases j with _ | ⟨l, q, m'⟩
    · rfl
    · simp only [smallSeriesRecipeIndex, dif_pos hj.2.2]
      rfl
  · rw [hmon0]
    rcases j with _ | ⟨l, q, m'⟩
    · simp [smallSeriesRecipeIndex, mixedSeparatedMonomial, smallSeriesSlotCharge]
    · simp only [smallSeriesRecipeIndex, dif_pos hj.2.2, mixedSeparatedMonomial, smallSeriesSlotCharge]
      by_cases h0 : ν = 0 <;> simp [h0]
  · rw [hmon0]
    rcases j with _ | ⟨l, q, m'⟩
    · simp only [smallSeriesRecipeIndex, mixedSeparatedMonomial, smallSeriesSlotCharge, smallSeriesSlotData]
      cases hd : S.damped
      · simp
      · simp [smallOmega_mul_den]
    · simp only [smallSeriesRecipeIndex, dif_pos hj.2.2, mixedSeparatedMonomial, smallSeriesSlotCharge,
        smallSeriesSlotData]
      simp only [Matrix.cons_val_one, Matrix.head_cons]
      rw [mixedSmallSlopeIndex_real]
      by_cases h0 : ν = 0
      · subst h0
        simp [mixedSmallSlopeShift_zero]
      · simp [h0]
  · rw [hmon0]
    rcases j with _ | ⟨l, q, m'⟩
    · simp [smallSeriesRecipeIndex, mixedSeparatedMonomial, smallSeriesSlotData, smallSlotPowersClass,
        mixedMonomialClass]
    · simp only [smallSeriesRecipeIndex, dif_pos hj.2.2, mixedSeparatedMonomial, smallSeriesSlotData,
        smallSlotPowersClass, mixedMonomialClass]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply, CharP.cast_eq_zero,
        sub_zero, Int.toNat_sub_toNat_neg, mixedSmallInverseIndex]
      ext
      · simp only
        have h1 := Int.toNat_sub_toNat_neg ((l : ℤ) - ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ)))
        rw [show (((q : ℤ) - (mixedSmallInverseShift S ν : ℤ)) - (l : ℤ)) =
          -((l : ℤ) - ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ))) by ring, h1]
        push_cast
        ring
      · simp only
        have h2 := Int.toNat_sub_toNat_neg ((q : ℤ) - (mixedSmallInverseShift S ν : ℤ))
        rw [neg_sub] at h2
        omega

open Classical in
/-- After the bin transition, at every exponent the flag evaluation of the word jet of the small-damping presentation
value of a charge `ν` at bin `p` has the coefficient of the selected terms of the word jet of the separated recipe at
slope `0`, at a charge of the small-damping presentations. -/
theorem smallValue_true_flagEvaluation_coeff_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hcs : ν ∈ smallChargeSet S) (p : ℤ)
    (sign : Bool) (e : Space m) :
    ((smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)).coeff (exponentOfCoordinates m e) =
      ∑ᶠ q : ℕ, if SmallRecipeJetSelected S ν (fastGevreyDegree κ.gevrey p) word.length q then
        (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff (exponentOfCoordinates m e)
      else 0 := by
  set E := fastExtension D
  set Y := fastChartData A
  set Q := fastGevreyDegree κ.gevrey p
  set P := smallBasePres g Y ν hν
  set n₀ := word.length
  set Ψ := smallShiftAction g ν
  obtain ⟨u, hu, hGan, hGsum⟩ := smallRecipeSeries_hasSum g G I κ ν hν hcs p
    (fun l e' m' => smallSeparatedSum_analyticOnNhd G I ν hν l e' m')
  obtain ⟨s₀, ρ₀, hs₀, hρ₀, hmem⟩ := exists_smallShiftAction_mem_region g κ ν hν
  obtain ⟨K₀, hK₀, hcauchy⟩ := norm_mixedOutputJet_le C word
  obtain ⟨hboxo, hbbox, hboxdom, hboxO⟩ := smallBox_props (b := b) g κ
  set s₁ := min s₀ κ.slot
  have hs₁ : 0 < s₁ := lt_min hs₀ κ.slot_pos
  have hs₁le : s₁ ≤ 2 * κ.slot := (min_le_right _ _).trans (by linarith [κ.slot_pos])
  set U := Metric.ball (0 : Fin P.count → ℂ) s₁ ×ˢ κ.box
  have hUo : IsOpen U := Metric.isOpen_ball.prod hboxo
  have hmemU : ∀ y ∈ U, ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ₀,
      Ψ v (y, fastCoefficientPoint Y y.2) ∈ smallSeriesRegion g κ := by
    intro y hy v hv
    refine hmem y (fun t => ?_) hy.2 v hv
    have h1 : ‖y.1‖ < s₁ := by simpa using hy.1
    exact lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y.1 t) h1) (min_le_left _ _)
  set Gt : Option (ℕ × ℕ × ℕ) → SmallActionPoint g → ℂ := fun t => smallSeriesTerm g E ν Q t
  have hshiftAn : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, ∀ v,
      AnalyticAt ℂ (fun v' => Ψ v' (y, fastCoefficientPoint Y y.2)) v := by
    intro y v
    have h1 := analyticOnNhd_smallShiftAction g ν (v, (y, fastCoefficientPoint Y y.2)) (Set.mem_univ _)
    exact AnalyticAt.comp (g := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × SmallActionPoint g =>
      smallShiftAction g ν q.1 q.2) (f := fun v' => (v', (y, fastCoefficientPoint Y y.2))) h1
      (analyticAt_id.prod analyticAt_const)
  have hGv : ∀ t, ∀ y ∈ U, AnalyticOnNhd ℂ (fun v => Gt t (Ψ v (y, fastCoefficientPoint Y y.2)))
      (Metric.ball 0 ρ₀) := by
    intro t y hy v hv
    exact AnalyticAt.comp (g := Gt t) (f := fun v' => Ψ v' (y, fastCoefficientPoint Y y.2))
      (hGan t _ (hmemU y hy v hv)) (hshiftAn y v)
  have hGb : ∀ t, ∀ y ∈ U, ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ₀,
      ‖Gt t (Ψ v (y, fastCoefficientPoint Y y.2))‖ ≤ u t :=
    fun t y hy v hv => (hGsum _ (hmemU y hy v hv)).1 t
  set Fj : Option (ℕ × ℕ × ℕ) → (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun t y =>
    mixedOutputJet C (fun v => Gt t (Ψ v (y, fastCoefficientPoint Y y.2))) word 0
  have hFsum : ∀ y ∈ U, HasSum (fun t => Fj t y) (smallValue g Y word κ.cutoff κ.gevrey ν true p y) := by
    intro y hy
    have h1 := mixedOutputJet_hasSum C word (fun t v => Gt t (Ψ v (y, fastCoefficientPoint Y y.2))) hρ₀ hu
      (fun t => hGv t y hy) (fun t v hv => hGb t y hy v hv)
    have h2 : mixedOutputJet C (fun v => ∑' t, Gt t (Ψ v (y, fastCoefficientPoint Y y.2))) word 0 =
        smallValue g Y word κ.cutoff κ.gevrey ν true p y :=
      mixedOutputJet_congr_ball C (fun v hv => ((hGsum _ (hmemU y hy v hv)).2).tsum_eq) word 0
        (Metric.mem_ball_self hρ₀)
    rw [← h2]
    exact h1
  have hFb : ∀ t, ∀ y ∈ U, ‖Fj t y‖ ≤ K₀ * u t / ρ₀ ^ n₀ := fun t y hy =>
    hcauchy _ ρ₀ (u t) hρ₀ (hGv t y hy) (fun v hv => hGb t y hy v hv)
  have hFan : ∀ t, AnalyticOnNhd ℂ (Fj t) U := by
    intro t
    set U' : Set (((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S)) :=
      U ×ˢ Metric.ball 0 ρ₀
    have hU'o : IsOpen U' := hUo.prod Metric.isOpen_ball
    have hF' : AnalyticOnNhd ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
        Gt t (Ψ q.2 (q.1, fastCoefficientPoint Y q.1.2))) U' := by
      intro q hq
      have hpt : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
          fastCoefficientPoint Y q.1.2) q := by
        have hw : ∀ j : Fin a, q.1.2 ∈ (Y.bounded j).domain := by
          intro j
          have hdom := hboxdom hq.1.2
          exact Set.mem_iInter.mp hdom.2 j
        have hproj : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
            q.1.2) q :=
          AnalyticAt.comp (g := fun p : (Fin P.count → ℂ) × ComplexSpace n => p.2)
            (f := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) => q.1)
            analyticAt_snd analyticAt_fst
        exact AnalyticAt.comp (g := fastCoefficientPoint Y)
          (f := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) => q.1.2)
          (fastCoefficientPoint_analyticAt A hw) hproj
      have hin : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
          (q.2, (q.1, fastCoefficientPoint Y q.1.2))) q :=
        analyticAt_snd.prod (analyticAt_fst.prod hpt)
      have hsh := analyticOnNhd_smallShiftAction g ν (q.2, (q.1, fastCoefficientPoint Y q.1.2))
        (Set.mem_univ _)
      have hΨq : AnalyticAt ℂ (fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
          Ψ q.2 (q.1, fastCoefficientPoint Y q.1.2)) q :=
        AnalyticAt.comp (g := fun q : ((ℂ × ℂ) × MixedCoefficientPoint S) × SmallActionPoint g =>
          smallShiftAction g ν q.1 q.2)
          (f := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
            (q.2, (q.1, fastCoefficientPoint Y q.1.2))) hsh hin
      exact AnalyticAt.comp (g := Gt t) (hGan t _ (hmemU q.1 hq.1 q.2 hq.2)) hΨq
    have hjet := analyticOnNhd_mixedOutputJet_param C word hU'o hF'
    intro y hy
    have hy' : (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ∈ U' := ⟨hy, Metric.mem_ball_self hρ₀⟩
    exact AnalyticAt.comp (g := fun q : ((Fin P.count → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
      mixedOutputJet C (fun v => Gt t (Ψ v (q.1, fastCoefficientPoint Y q.1.2))) word q.2)
      (f := fun y : (Fin P.count → ℂ) × ComplexSpace n => (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))
      (hjet _ hy') (analyticAt_id.prod analyticAt_const)
  -- the formal side is summable
  have hsumm := mixedSmall_recipe_summable C (mixedRegime A) (small_regime_order_lt g) A rfl word sign
  set X : ℕ → ComplexOrdinaryGerm b := fun q =>
    (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff (exponentOfCoordinates m e)
  have hZfin : {q | X q ≠ 0}.Finite := hsumm.2 _
  set Z := hZfin.toFinset
  set Nn : Option (ℕ × ℕ × ℕ) → ℕ := fun j => mixedSeparatedNumbering S 0 (smallSeriesRecipeIndex S ν j)
  let jOf : ℕ → Option (ℕ × ℕ × ℕ) := fun q =>
    if hq : ∃ j, smallSeriesActive S ν Q j ∧ Nn j = q / 11 ^ n₀ then hq.choose else none
  have hjOf : ∀ q, SmallRecipeJetSelected S ν Q n₀ q →
      smallSeriesActive S ν Q (jOf q) ∧ Nn (jOf q) = q / 11 ^ n₀ := by
    intro q hq
    have hq' : ∃ j, smallSeriesActive S ν Q j ∧ Nn j = q / 11 ^ n₀ := (smallRecipeJetSelected_iff ν Q n₀ q).mp hq
    have e : jOf q = hq'.choose := dif_pos hq'
    rw [e]
    exact hq'.choose_spec
  have hinj : ∀ j₁ j₂, smallSeriesActive S ν Q j₁ → smallSeriesActive S ν Q j₂ → Nn j₁ = Nn j₂ → j₁ = j₂ :=
    fun j₁ j₂ h₁ h₂ h => smallSeriesRecipeIndex_injOn I ν Q h₁ h₂ h
  set T := (Z.filter fun q => SmallRecipeJetSelected S ν Q n₀ q).image jOf
  have hTact : ∀ j ∈ T, smallSeriesActive S ν Q j := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact (hjOf q (Finset.mem_filter.mp hq).2).1
  have hpow : 0 < 11 ^ n₀ := by positivity
  have hdivk : ∀ N k, k < 11 ^ n₀ → (11 ^ n₀ * N + k) / 11 ^ n₀ = N := by
    intro N k hk
    rw [Nat.mul_add_div hpow, Nat.div_eq_of_lt hk, add_zero]
  have hterm : ∀ t, smallSeriesActive S ν Q t → (P.flagEvaluation (Fj t)).coeff (exponentOfCoordinates m e) =
      ∑ q ∈ Finset.range (11 ^ n₀), X (11 ^ n₀ * Nn t + q) := by
    intro t ht
    have hid := small_term_identity (C := C) g I κ word ν hν sign Q t ht hs₁ hs₁le
    have hid' : P.flagEvaluation (Fj t) = ∑ q ∈ Finset.range (11 ^ word.length),
        mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign
          (11 ^ word.length * Nn t + q) := hid
    rw [hid', Hilbert16.Retest.CoefficientArray.coeff_sum]
  have hT : ∀ t ∉ T, (P.flagEvaluation (Fj t)).coeff (exponentOfCoordinates m e) = 0 := by
    intro t htT
    by_cases ht : smallSeriesActive S ν Q t
    · rw [hterm t ht]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_contra hne
      apply htT
      have hk' : k < 11 ^ n₀ := Finset.mem_range.mp hk
      set q := 11 ^ n₀ * Nn t + k
      have hsel : SmallRecipeJetSelected S ν Q n₀ q :=
        (smallRecipeJetSelected_iff ν Q n₀ q).mpr ⟨t, ht, by rw [hdivk _ _ hk']⟩
      have hqZ : q ∈ Z := hZfin.mem_toFinset.mpr hne
      have heq : jOf q = t := hinj _ _ (hjOf q hsel).1 ht (by rw [(hjOf q hsel).2, hdivk _ _ hk'])
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqZ, hsel⟩, heq⟩
    · have hz : Fj t = fun _ => 0 := by
        funext y
        have hG0 : Gt t = fun _ => 0 := smallSeriesTerm_eq_zero_of_not_active g E ν Q t ht
        show mixedOutputJet C (fun v => Gt t (Ψ v (y, fastCoefficientPoint Y y.2))) word 0 = 0
        rw [hG0, mixedOutputJet_zero_fun]
      rw [hz, flagEvaluation_zero_fun]
      rfl
  rw [flagEvaluation_tsum_coeff P Fj _ hs₁ hboxo hbbox hboxdom (hu.mul_left K₀ |>.div_const (ρ₀ ^ n₀))
    hFan (fun t y hy => by simpa [mul_div_assoc] using hFb t y hy) (fun y hy => (hFsum y hy).tsum_eq.symm) e T hT]
  rw [Finset.sum_congr rfl fun t htT => hterm t (hTact t htT)]
  -- reindex the finite sum
  set φ : Option (ℕ × ℕ × ℕ) × ℕ → ℕ := fun x => 11 ^ n₀ * Nn x.1 + x.2
  have hφinj : Set.InjOn φ ↑(T ×ˢ Finset.range (11 ^ n₀)) := by
    intro x hx y hy hxy
    have hx2 : x.2 < 11 ^ n₀ := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    have hy2 : y.2 < 11 ^ n₀ := Finset.mem_range.mp (Finset.mem_product.mp hy).2
    have h1 : Nn x.1 = Nn y.1 := by
      have := congrArg (· / 11 ^ n₀) hxy
      simpa [φ, hdivk _ _ hx2, hdivk _ _ hy2] using this
    have h2 : x.2 = y.2 := by
      have : φ x = φ y := hxy
      simp only [φ, h1] at this
      omega
    exact Prod.ext (hinj _ _ (hTact _ (Finset.mem_product.mp hx).1) (hTact _ (Finset.mem_product.mp hy).1) h1) h2
  rw [← Finset.sum_product' (f := fun t k => X (11 ^ n₀ * Nn t + k)),
    show (∑ x ∈ T ×ˢ Finset.range (11 ^ n₀), X (11 ^ n₀ * Nn x.1 + x.2)) =
      ∑ x ∈ T ×ˢ Finset.range (11 ^ n₀), X (φ x) from rfl,
    ← Finset.sum_image hφinj]
  symm
  rw [finsum_eq_sum_of_support_subset (s := Z.filter fun q => SmallRecipeJetSelected S ν Q n₀ q)]
  · rw [Finset.sum_congr rfl fun q hq => if_pos (Finset.mem_filter.mp hq).2]
    apply Finset.sum_subset
    · intro q hq
      obtain ⟨hqZ, hsel⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_image.mpr ⟨(jOf q, q % 11 ^ n₀), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hpow)
      · show 11 ^ n₀ * Nn (jOf q) + q % 11 ^ n₀ = q
        rw [(hjOf q hsel).2]
        exact Nat.div_add_mod q (11 ^ n₀)
    · intro q hq hqn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hxT, hxk⟩ := Finset.mem_product.mp hx
      have hk' : x.2 < 11 ^ n₀ := Finset.mem_range.mp hxk
      have hsel : SmallRecipeJetSelected S ν Q n₀ (φ x) :=
        (smallRecipeJetSelected_iff ν Q n₀ _).mpr ⟨x.1, hTact _ hxT, by simp only [φ]; rw [hdivk _ _ hk']⟩
      by_contra hne
      exact hqn (Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hne, hsel⟩)
  · intro q hq
    rw [Function.mem_support] at hq
    by_cases hsel : SmallRecipeJetSelected S ν Q n₀ q
    · rw [if_pos hsel] at hq
      exact Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hq, hsel⟩
    · rw [if_neg hsel] at hq
      exact absurd rfl hq

open Classical in
/-- After the bin transition, at every exponent the flag evaluation of the word jet of the small-damping presentation
value of a charge `ν` at bin `p` has the coefficient of the selected terms of the word jet of the separated recipe at
slope `0` (the statement of `smallValue_true_flagEvaluation_coeff`). Source: `08-mixed.tex:468–517,525–553,691–705,
737–768,1130–1135,1166–1183,1366–1408`; `07-regular.tex:478–509`. -/
theorem smallValue_true_flagEvaluation_coeff_aux {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (sign : Bool) (e : Space m) :
    ((smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)).coeff (exponentOfCoordinates m e) =
      ∑ᶠ q : ℕ, if SmallRecipeJetSelected S ν (fastGevreyDegree κ.gevrey p) word.length q then
        (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff (exponentOfCoordinates m e)
      else 0 := by
  by_cases hcs : ν ∈ smallChargeSet S
  · exact smallValue_true_flagEvaluation_coeff_charge g G I κ word ν hν hcs p sign e
  · have hval : smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p = fun _ => 0 := by
      funext y
      have h0 : smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y = fun _ => 0 := by
        funext v
        simp only [smallValueShift, smallBaseValueAt, if_neg hcs]
      show mixedOutputJet C (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y) word 0 = 0
      rw [h0, mixedOutputJet_zero_fun]
    have hz : (smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) = 0 := by
      rw [hval]
      exact flagEvaluation_zero_fun _
    rw [hz]
    symm
    refine (finsum_eq_zero_of_forall_eq_zero fun q => ?_).trans rfl
    rw [if_neg]
    intro hsel
    obtain ⟨j, hj, -⟩ := (smallRecipeJetSelected_iff ν _ _ q).mp hsel
    apply hcs
    rcases j with _ | ⟨l, q', m'⟩
    · simp only [smallSeriesActive] at hj
      rw [hj]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hj.2.2

end SmallAssembly2

end Hilbert16.MixedLayers

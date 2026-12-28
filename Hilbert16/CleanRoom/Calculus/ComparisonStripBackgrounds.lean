import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonTrialInterpolants
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Common background controls on the pole-free interpolation strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- One constant controls the actual chart backgrounds for every
ordinary input analytic on the chosen interpolation strip and taking
values in the same compact part of the old chart. Use a smaller strip
for the Cauchy discs, which stay inside the supplied ordinary domain.
Source: `02-flags.tex:352–364,735–774`; `04-calculus.tex:695–709,751–812`. -/
theorem FlagChartExtension.controlledBackgrounds_on_strip (E : FlagChartExtension C)
    (J : ℕ) {W : ℝ} (width : 0 < W) {K : Set (ComplexSpace n)} (compact : IsCompact K)
    (inside : K ⊆ E.domain) :
    ∃ M : ℝ, 0 < M ∧ ∀ (f : ℂ → ComplexSpace n),
      AnalyticOnNhd ℂ f {z | |z.im| < W} → MapsTo f {z | |z.im| < W} K →
      ∀ l, ∃ B : ControlledBackground J, B.domain = {z | |z.im| < W / 2} ∧
        B.value = (fun z => E.background (f z) l) ∧
        B.reference = (fun t : ℝ => E.background (f t) l) ∧ B.constant ≤ M := by
  classical
  let D : Set ℂ := {z | |z.im| < W}
  let U : Set ℂ := {z | |z.im| < W / 2}
  let radius := W / 4
  have radPos : 0 < radius := by dsimp [radius]; positivity
  have openD : IsOpen D := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have openU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have compactBounds (l : Fin m) :=
    compact.exists_bound_of_continuousOn ((E.background_analytic l).continuousOn.mono inside)
  choose bound bounded using compactBounds
  let size := 1 + ∑ l, |bound l|
  have sizePos : 0 < size := by dsimp [size]; positivity
  have common (l : Fin m) (x : ComplexSpace n) (hx : x ∈ K) : ‖E.background x l‖ ≤ size := by
    refine (bounded l x hx).trans ((le_abs_self _).trans ?_)
    exact (Finset.single_le_sum (f := fun l => |bound l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)).trans
      (by dsimp only [size]; linarith)
  let growth := max 1 radius⁻¹
  have growth_ge : 1 ≤ growth := le_max_left _ _
  let M : ℝ := ((J + 1).factorial : ℝ) * size * growth ^ (J + 1)
  have Mpos : 0 < M := by
    dsimp only [M]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos (J + 1)) sizePos)
      (pow_pos (zero_lt_one.trans_le growth_ge) _)
  refine ⟨M, Mpos, ?_⟩
  intro f analytic range l
  let g := fun z => E.background (f z) l
  let reference : ℝ → ℂ := fun t => g (t : ℂ)
  have analyticG : AnalyticOnNhd ℂ g D := fun z hz =>
    (E.background_analytic l _ (inside (range hz))).comp (analytic z hz)
  have belongs (z : ℂ) (hz : z ∈ U) :
      closedBall z radius ⊆ D := by
    intro w hw
    have d : ‖w - z‖ ≤ radius := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    have imag := (Complex.abs_im_le_norm (w - z)).trans d
    rw [Complex.sub_im] at imag
    have delta : |w.im| ≤ |z.im| + radius :=
      (abs_sub_abs_le_abs_sub _ _).trans imag |> fun paid => by linarith
    change |z.im| < W / 2 at hz
    change |w.im| < W
    dsimp only [radius] at delta
    linarith
  have cauchy (a : ℕ) (ha : a ≤ J + 1) (z : ℂ) (hz : z ∈ U) :
      ‖iteratedDeriv a g z‖ ≤ M := by
    refine (norm_iteratedDeriv_le_of_closedBall radPos ((analyticG.mono (belongs z hz)).differentiableOn)
      (fun w hw => common l (f w) (range (belongs z hz hw))) a).trans ?_
    have fac : (a.factorial : ℝ) ≤ ((J + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le ha
    have inv : radius⁻¹ ^ a ≤ growth ^ (J + 1) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr radPos.le) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ growth_ge ha)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right fac sizePos.le) inv (by positivity) (by positivity)
  have realPoint (t : ℝ) : (t : ℂ) ∈ U := by
    change |(t : ℂ).im| < W / 2
    simpa only [Complex.ofReal_im, abs_zero] using half_pos width
  have smoothRef : ContDiff ℝ (J + 1) reference := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have point : (t : ℂ) ∈ D := belongs _ (realPoint t) (mem_closedBall_self radPos.le)
    exact (((analyticG _ point).restrictScalars (𝕜 := ℝ)).contDiffAt).comp t
      Complex.ofRealCLM.contDiff.contDiffAt
  have sub : U ⊆ D := fun z hz => belongs z hz (mem_closedBall_self radPos.le)
  refine ⟨{
    domain := U
    domain_open := openU
    reference := reference
    value := g
    smooth := ((analyticG.contDiffOn openD.uniqueDiffOn).restrict_scalars ℝ).mono sub
    reference_smooth := smoothRef
    constant := M
    constant_positive := Mpos
    comparison := ?_
    real_jet_bound := ?_ }, rfl, rfl, rfl, le_rfl⟩
  · intro a ha u v hv
    have height : |v| < W / 2 := by
      change |((u : ℂ) + Complex.I * v).im| < W / 2 at hv
      simpa using hv
    have segment (t : ℝ) (ht : t ∈ uIcc 0 v) : (u : ℂ) + Complex.I * t ∈ U := by
      have hb : |t| ≤ |v| := by
        rcases le_total 0 v with pos | neg
        · rw [uIcc_of_le pos] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg pos]
          exact ht.2
        · rw [uIcc_of_ge neg] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos neg]
          linarith [ht.1]
      change |((u : ℂ) + Complex.I * t).im| < W / 2
      simpa using hb.trans_lt height
    exact holomorphic_taylor_comparison openD analyticG.differentiableOn EventuallyEq.rfl J
      (fun t ht => sub (segment t ht)) (fun t ht => cauchy _ le_rfl _ (segment t ht)) a ha
  · intro a ha u _
    have point : ((0 : ℂ) + (u : ℂ) * 1) ∈ D := by simpa using sub (realPoint u)
    have jet := holomorphicLine_realJet openD analyticG u 1 0 a point
    simp only [one_pow, mul_one, zero_add, one_mul] at jet
    have same : realJet a reference u = iteratedDeriv a g (u : ℂ) := by
      simpa only [reference, mul_one, zero_add] using jet
    rw [same]
    exact cauchy a ha _ (realPoint u)

#print axioms FlagChartExtension.controlledBackgrounds_on_strip

/-- Every member of the chosen interpolation scheme has controlled old
backgrounds on one narrower substrip, with the control constant independent
of the members and their trial values. The compact set is the closure of
the interpolation box inside the old chart domain.
Source: `02-flags.tex:352–364,735–774`; `04-calculus.tex:695–709,751–812,839–855`. -/
theorem comparisonInterpolants_controlledBackgrounds (E : FlagChartExtension C)
    (J : ℕ) (Q : OrdinaryInterpolationRequest n b) (fit : closure Q.room.larger ⊆ E.domain) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : OrdinaryInterpolationScheme Q) (ι : Type)
      (I : OrdinaryInterpolationFamilyInput S ι) (V : ControlledOrdinaryInterpolants I),
      ∀ a l, ∃ B : ControlledBackground J, B.domain = {z | |z.im| < Q.width / 2} ∧
        B.value = (fun z => E.background ((V.selected a).test.value z) l) ∧
        B.reference = (fun t : ℝ => E.background ((V.selected a).test.value t) l) ∧ B.constant ≤ M := by
  obtain ⟨M, positive, controls⟩ :=
    FlagChartExtension.controlledBackgrounds_on_strip E J Q.width_positive Q.room.larger_compact_closure fit
  refine ⟨M, positive, fun S ι I V a l => ?_⟩
  let T := (V.selected a).test
  have analytic : AnalyticOnNhd ℂ T.value (interpolationStrip Q.width) :=
    (V.selected a).domain ▸ T.holomorphic
  exact controls T.value analytic (fun z hz => subset_closure ((V.selected a).ordinary_range z hz)) l

#print axioms comparisonInterpolants_controlledBackgrounds

end Hilbert16.CleanRoom

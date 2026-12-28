import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CentreComparison
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRealSheet
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PathRoots
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SelectedTubeSheet
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
import Hilbert16.TerminalModels.RealFactorCharts
/-! # Tested sheets with recorded values

The strict estimates of a sampled root persist at near inputs with the same curve and the same height, so a
tested sheet has recorded values on a smaller domain. At a real point the curve is constant, and the height
can be taken so small that the ball of the record lies in the room of the sheet.
Source: `04-calculus.tex:95–109,223–241,675–687,825–855,889–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

section Near

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {X : CentreScheme F n q}
  {E : Fin q → LiftedFunction Tag ((n + q) + k)} {t : Tag}

/-- The strict estimates of a root at one sampled input.
Source: `04-calculus.tex:825–855,889–939`. -/
structure CurveSample (X : CentreScheme F n q) (y : ComplexSpace (n + k)) (x : ComplexSpace q) (v size : ℝ)
    (γ : ℝ → Space (n + k)) : Prop where
  positive : 0 < v
  short : v ≤ X.height
  size_one : 1 ≤ size
  cheap : size ^ (X.order + 1) * v ≤ 1
  curve : FarCurve F X.room (Real.exp 1 * X.level) X.order X.power size γ
  ordinary_value : ∀ j : Fin n,
    ‖realTaylor X.order (fun t => (γ t (Fin.castAdd k j) : ℂ)) 0 v - y (Fin.castAdd k j)‖ < v ^ X.order
  centre : ‖x - curveCentre X.branch X.order γ v‖ < v ^ X.broad

/-- The sampled root is recorded at all near inputs. -/
theorem CurveSample.near {y : ComplexSpace (n + k)} {g : ComplexSpace (n + k) → ComplexSpace q} {v size : ℝ}
    {γ : ℝ → Space (n + k)} (h : CurveSample X y (g y) v size γ) (continuous : ContinuousAt g y)
    (zero : ∀ᶠ w in 𝓝 y, ZeroAt E t w (g w)) (single : ∀ᶠ w in 𝓝 y, SingleZero E t w (g w) (4 * v ^ X.broad)) :
    ∀ᶠ w in 𝓝 y, CurveRoot X E t w (g w) v size γ := by
  have ordinary : ∀ᶠ w in 𝓝 y, ∀ j : Fin n,
      ‖realTaylor X.order (fun t => (γ t (Fin.castAdd k j) : ℂ)) 0 v - w (Fin.castAdd k j)‖ < v ^ X.order :=
    eventually_all.mpr fun j => by
      have moves : ContinuousAt (fun w : ComplexSpace (n + k) =>
          ‖realTaylor X.order (fun t => (γ t (Fin.castAdd k j) : ℂ)) 0 v - w (Fin.castAdd k j)‖) y :=
        (continuous_const.sub (continuous_apply (Fin.castAdd k j))).norm.continuousAt
      exact moves.eventually (gt_mem_nhds (h.ordinary_value j))
  have centre : ∀ᶠ w in 𝓝 y, ‖g w - curveCentre X.branch X.order γ v‖ < v ^ X.broad :=
    ((continuous.sub continuousAt_const).norm).eventually (gt_mem_nhds h.centre)
  filter_upwards [ordinary, centre, zero, single] with w h₁ h₂ h₃ h₄
  exact ⟨h.positive, h.short, h.size_one, h.cheap, h.curve, fun j => (h₁ j).le, h₂.le, h₃, h₄⟩

/-- The root is recorded in the first band when the curve has the free inputs as its complex value.
Source: `04-calculus.tex:95–109,825–855,889–939`. -/
theorem CurveSample.firstBand_near {y : ComplexSpace (n + k)} {g : ComplexSpace (n + k) → ComplexSpace q} {v size : ℝ}
    {γ : ℝ → Space (n + k)} (h : CurveSample X y (g y) v size γ) (continuous : ContinuousAt g y)
    (zero : ∀ᶠ w in 𝓝 y, ZeroAt E t w (g w)) (single : ∀ᶠ w in 𝓝 y, SingleZero E t w (g w) (4 * v ^ X.broad))
    (free : ∀ l, ∃ ξ : ℂ, Complex.exp ξ = y (Fin.natAdd n l) ∧ |ξ.im| < Real.pi ∧
      |ξ.re - γ 0 (Fin.natAdd n l)| < 1 / 2 ∧
        ‖realTaylor X.order (fun t => (γ t (Fin.natAdd n l) : ℂ)) 0 v - ξ‖ <
          v ^ X.order * Real.exp (X.power * γ 0 (Fin.natAdd n l))) :
    ∀ᶠ w in 𝓝 y, FirstBandRoot X E t w (g w) := by
  choose ξ value low near taylor using free
  have nonzero (l : Fin k) : y (Fin.natAdd n l) ≠ 0 := by rw [← value l]; exact Complex.exp_ne_zero _
  -- the logarithms move continuously with the input
  let move (l : Fin k) (w : ComplexSpace (n + k)) : ℂ := ξ l + Complex.log (w (Fin.natAdd n l) / y (Fin.natAdd n l))
  have moves (l : Fin k) : ContinuousAt (move l) y := by
    refine continuousAt_const.add (ContinuousAt.clog ?_ ?_)
    · exact (continuous_apply (Fin.natAdd n l)).continuousAt.div_const _
    · rw [div_self (nonzero l)]
      exact Complex.one_mem_slitPlane
  have start (l : Fin k) : move l y = ξ l := by
    simp only [move, div_self (nonzero l), Complex.log_one, add_zero]
  have all : ∀ᶠ w in 𝓝 y, ∀ l, w (Fin.natAdd n l) ≠ 0 ∧ |(move l w).im| < Real.pi ∧
      |(move l w).re - γ 0 (Fin.natAdd n l)| < 1 / 2 ∧
        ‖realTaylor X.order (fun t => (γ t (Fin.natAdd n l) : ℂ)) 0 v - move l w‖ <
          v ^ X.order * Real.exp (X.power * γ 0 (Fin.natAdd n l)) := by
    refine eventually_all.mpr fun l => ?_
    have h₁ : ∀ᶠ w : ComplexSpace (n + k) in 𝓝 y, w (Fin.natAdd n l) ≠ 0 :=
      (continuous_apply (Fin.natAdd n l)).continuousAt.eventually_ne (nonzero l)
    have h₂ : ∀ᶠ w in 𝓝 y, |(move l w).im| < Real.pi :=
      (Complex.continuous_im.continuousAt.comp (moves l)).abs.eventually (gt_mem_nhds (by
        change |(move l y).im| < _
        rw [start l]
        exact low l))
    have h₃ : ∀ᶠ w in 𝓝 y, |(move l w).re - γ 0 (Fin.natAdd n l)| < 1 / 2 :=
      ((Complex.continuous_re.continuousAt.comp (moves l)).sub continuousAt_const).abs.eventually (gt_mem_nhds (by
        change |(move l y).re - _| < _
        rw [start l]
        exact near l))
    have h₄ : ∀ᶠ w in 𝓝 y, ‖realTaylor X.order (fun t => (γ t (Fin.natAdd n l) : ℂ)) 0 v - move l w‖ <
        v ^ X.order * Real.exp (X.power * γ 0 (Fin.natAdd n l)) :=
      (continuousAt_const.sub (moves l)).norm.eventually (gt_mem_nhds (by
        change ‖realTaylor X.order (fun t => (γ t (Fin.natAdd n l) : ℂ)) 0 v - move l y‖ < _
        rw [start l]
        exact taylor l))
    exact h₁.and (h₂.and (h₃.and h₄))
  filter_upwards [h.near continuous zero single, all] with w root good
  refine ⟨v, size, γ, fun l => move l w, root, fun l => ⟨?_, (good l).2.1, (good l).2.2.1.le, (good l).2.2.2.le⟩⟩
  change Complex.exp (ξ l + Complex.log _) = _
  rw [Complex.exp_add, value l, Complex.exp_log (div_ne_zero (good l).1 (nonzero l)), mul_div_cancel₀ _ (nonzero l)]

/-- The root is recorded by a free path when the curve runs along it.
Source: `04-calculus.tex:223–231,825–855,889–939,998–1004`. -/
theorem CurveSample.path_near {path : ℂ → Fin k → ℂ} {sign : Bool} {z : ℂ} {y : ComplexSpace (n + k)}
    {g : ComplexSpace (n + k) → ComplexSpace q} {size : ℝ} {γ : ℝ → Space (n + k)}
    (h : CurveSample X y (g y) (signedHeight sign z) size γ) (continuous : ContinuousAt g y)
    (zero : ∀ᶠ w in 𝓝 y, ZeroAt E t w (g w))
    (single : ∀ᶠ w in 𝓝 y, SingleZero E t w (g w) (4 * signedHeight sign z ^ X.broad))
    (along : ∀ s l, γ s (Fin.natAdd n l) = pathCurve path sign z.re s l)
    (smooth : ∀ l, ContDiffAt ℝ ∞ (fun u : ℝ => (path u l).re) z.re)
    {last : Fin k} (isLast : (F.freeNode last).val + 1 = m) (low : |z.im| < Real.pi)
    (inner : |(Complex.exp z).im| < Real.pi) (input : y (Fin.natAdd n last) = Complex.exp (Complex.exp z)) :
    ∀ᶠ w in 𝓝 y, PathRoot X E t path sign w (g w) := by
  have tolerance := pathTolerance_positive sign X.order X.power low inner h.positive smooth
  have near : ∀ᶠ w : ComplexSpace (n + k) in 𝓝 y,
      ‖w (Fin.natAdd n last) - Complex.exp (Complex.exp z)‖ < pathTolerance path sign X.order X.power z :=
    ((continuous_apply (Fin.natAdd n last)).continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds (by
      change ‖y (Fin.natAdd n last) - _‖ < _
      rw [input, sub_self, norm_zero]
      exact tolerance))
  filter_upwards [h.near continuous zero single, near] with w root good
  exact ⟨z, size, γ, last, isLast, low, inner, along, root, good⟩

end Near

section Sheets

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {X : CentreScheme F n q}
  {K : SheetRule Tag m n k q} {sign : Bool} {band : Fin m}

/-- A tested sheet with recorded values near its input is a recorded sheet on a smaller domain. -/
theorem recordedSheet_of_near {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y) (mark : PathLift Tag k)
    (lift : sheet.lift = mark.1) (first : band = S.context.firstBand → mark.2 = none)
    (near : ∀ᶠ w in 𝓝 y, Recorded P X sign band mark w (sheet.graph w))
    (kept : ∀ᶠ w in 𝓝 y, K sign band mark w (sheet.graph w)) :
    ∃ chosen : TestedSheet P sign band y, RecordedSheet S X K sign band mark chosen ∧
      chosen.graph = sheet.graph ∧ chosen.domain ⊆ sheet.domain := by
  obtain ⟨D, inside, openD, hit⟩ := _root_.mem_nhds_iff.mp
    ((near.and kept).and (sheet.domain_open.mem_nhds sheet.contains))
  exact ⟨shrinkTestedSheet sheet D openD (fun w hw => (inside hw).2) hit,
    ⟨lift, first, fun w hw => (inside hw).1.1, fun w hw => (inside hw).1.2⟩, rfl, fun w hw => (inside hw).2⟩

/-- The values of a tested sheet are zeros at its determination on the whole domain. -/
theorem testedSheet_zero_near {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y) :
    ∀ᶠ w in 𝓝 y, ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) sheet.lift w (sheet.graph w) := by
  filter_upwards [sheet.domain_open.mem_nhds sheet.contains] with w hw
  exact testedSheet_zeroAt sheet hw

/-- In a small ball about the value of a tested sheet its equations have a single zero at its determination.
Source: `04-calculus.tex:889–925`. -/
theorem testedSheet_single_near {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ w in 𝓝 y,
      SingleZero (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) sheet.lift w (sheet.graph w) r ∧
      (band.val = 0 → SingleZero (fun i => (P.equation i).central) sheet.lift w (sheet.graph w) r) := by
  have graphContinuous : ContinuousAt sheet.graph y :=
    sheet.graph_smooth.continuousOn.continuousAt (sheet.domain_open.mem_nhds sheet.contains)
  obtain ⟨ε, positive, room⟩ := Metric.isOpen_iff.mp sheet.ambient_open (y, sheet.graph y) (sheet.graph_room y sheet.contains)
  refine ⟨ε / 2, half_pos positive, ?_⟩
  have near : ∀ᶠ w in 𝓝 y, ‖sheet.graph w - sheet.graph y‖ < ε / 2 := by
    have h := (graphContinuous.sub (continuousAt_const (y := sheet.graph y))).norm
    have h' : Tendsto (fun w => ‖sheet.graph w - sheet.graph y‖) (𝓝 y) (𝓝 ‖sheet.graph y - sheet.graph y‖) := h
    rw [sub_self, norm_zero] at h'
    exact h'.eventually (gt_mem_nhds (half_pos positive))
  filter_upwards [near, Metric.ball_mem_nhds y positive, sheet.domain_open.mem_nhds sheet.contains] with w hw hball hdomain
  have inside (x : ComplexSpace q) (hx : ‖x - sheet.graph w‖ ≤ ε / 2) : (w, x) ∈ sheet.ambient := by
    refine room ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt hball ?_
    rw [dist_eq_norm]
    have h := norm_add_le (x - sheet.graph w) (sheet.graph w - sheet.graph y)
    rw [sub_add_sub_cancel] at h
    linarith
  have exact_ (x : ComplexSpace q) (hx : ‖x - sheet.graph w‖ ≤ ε / 2)
      (zero : ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) sheet.lift w x) : x = sheet.graph w := by
    refine sheet.unique w x hdomain (inside x hx) fun i => ?_
    obtain ⟨e, atZero⟩ := zero i
    exact (((P.equation i).raw sign ⟨band.castSucc, 0⟩).overlap _ _ ((sheet.equation_lift i).trans e.same_lift.symm)
      ⟨sheet.equation_room w x (inside x hx) i, e.contains⟩).trans atZero
  refine ⟨fun x x' hx hx' zero zero' => (exact_ x hx zero).trans (exact_ x' hx' zero').symm, fun atFirst => ?_⟩
  have central (x : ComplexSpace q) (hx : ‖x - sheet.graph w‖ ≤ ε / 2)
      (zero : ZeroAt (fun i => (P.equation i).central) sheet.lift w x) :
      ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) sheet.lift w x := by
    intro i
    obtain ⟨c, atZero⟩ := zero i
    let r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) sheet.lift (ordinaryGraphInput w x) :=
      ⟨sheet.equationRepresentative i, sheet.equation_room w x (inside x hx) i, sheet.equation_lift i⟩
    have read {α : PacketLabel m} (eq : α = PacketLabel.root m)
        (e : RepresentativeAt ((P.equation i).raw sign α) sheet.lift (ordinaryGraphInput w x)) : e.value = c.value := by
      subst eq
      exact (P.equation i).root_identity sign sheet.lift _ e c
    exact ⟨r, (read (zeroPrefix_root atFirst) r).trans atZero⟩
  exact fun x x' hx hx' zero zero' =>
    (exact_ x hx (central x hx zero)).trans (exact_ x' hx' (central x' hx' zero')).symm

private theorem realTaylor_const (M : ℕ) (c : ℂ) (v : ℝ) : realTaylor M (fun _ => c) 0 v = c := by
  unfold realTaylor
  rw [Finset.sum_eq_single 0]
  · simp [realJet]
  · intro a _ ne
    rw [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_const, if_neg ne, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h

/-- The real branch is recorded at the real points over the far region of a scheme.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/
theorem realSheet_recorded (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem) (height : 0 < X.height)
    (broad : 0 < X.broad) (sign : Bool) {y : Space (n + k)}
    (source : y ∈ R.problem.sourceDomain) (ordinary : packetOrdinaryInput y ∈ X.room)
    (far : packetFreeInput y ∈ farFree F (Real.exp 1 * X.level))
    (value : X.branch (Fin.append (packetOrdinaryInput y) fun l => Real.log (packetFreeInput y l)) = B.value y)
    (kept : ∀ᶠ z in 𝓝 (complexify y, complexify (B.value y)), K sign S.context.firstBand
      (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) z.1 z.2) :
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexify y),
      RecordedSheet S X K sign S.context.firstBand
        (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) sheet ∧
      sheet.graph (complexify y) = complexify (B.value y) := by
  obtain ⟨sheet, lift, center, _⟩ := firstBandRealTestedSheet R B sign source
  rw [← complexifyLinear_apply (B.value y), ← complexifyLinear_apply y]
  let p : Space k := packetFreeInput y
  let point : Space (n + k) := Fin.append (packetOrdinaryInput y) fun l => Real.log (p l)
  have positive (l : Fin k) : 0 < p l := far.1 l
  obtain ⟨r, r0, single⟩ := testedSheet_single_near sheet
  let v := min (min X.height 1) (r / 4)
  have v0 : 0 < v := lt_min (lt_min height one_pos) (by positivity)
  have v1 : v ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have small : 4 * v ^ X.broad ≤ r := by
    have h₁ : v ^ X.broad ≤ v := pow_le_of_le_one v0.le v1 (by omega)
    have h₂ : v ≤ r / 4 := min_le_right _ _
    linarith
  have constant (a : ℕ) (one : 1 ≤ a) (c : ℝ) : iteratedDeriv a (fun _ : ℝ => c) 0 = 0 := by
    rw [iteratedDeriv_const, if_neg (by omega)]
  have continuous : ContinuousAt sheet.graph (complexifyLinear (n + k) y) :=
    sheet.graph_smooth.continuousOn.continuousAt (sheet.domain_open.mem_nhds sheet.contains)
  have sample : CurveSample X (complexifyLinear (n + k) y) (sheet.graph (complexifyLinear (n + k) y)) v 1
      (fun _ => point) := by
    refine ⟨v0, (min_le_left _ _).trans (min_le_left _ _), le_rfl, by rw [one_pow, one_mul]; exact v1,
      ⟨contDiffAt_const, ?_, ?_, fun a one _ j => ?_, fun a one _ l => ?_⟩, fun j => ?_, ?_⟩
    · simpa only [point, Fin.append_left] using ordinary
    · have same : (fun l => Real.exp (point (Fin.natAdd n l))) = p := by
        funext l
        simp only [point, Fin.append_right, Real.exp_log (positive l)]
      rw [same]
      exact far
    · rw [constant a one, abs_zero]
      exact zero_le_one
    · rw [constant a one, abs_zero]
      exact (Real.exp_pos _).le
    · rw [realTaylor_const]
      have same : ((point (Fin.castAdd k j) : ℝ) : ℂ) = complexifyLinear (n + k) y (Fin.castAdd k j) := by
        rw [complexifyLinear_apply]
        simp only [point, Fin.append_left, packetOrdinaryInput, complexify]
      rw [same, sub_self, norm_zero]
      exact pow_pos v0 _
    · have same : curveCentre X.branch X.order (fun _ => point) v = complexifyLinear q (B.value y) := by
        rw [complexifyLinear_apply]
        funext i
        change realTaylor X.order (fun _ => (X.branch point i : ℂ)) 0 v = _
        rw [realTaylor_const, show X.branch point = B.value y from value]
        rfl
      rw [center, same, sub_self, norm_zero]
      exact pow_pos v0 _
  have near := sample.firstBand_near (E := fun i => (P.equation i).central) (t := sheet.lift) continuous
    ((testedSheet_zero_near sheet).mono fun w h => h.central_of_first S.context.firstBand_zero)
    (single.mono fun w h x x' hx hx' => h.2 S.context.firstBand_zero x x' (hx.trans small) (hx'.trans small))
    (fun l => ⟨(Real.log (p l) : ℂ), by
      rw [← Complex.ofReal_exp, Real.exp_log (positive l), complexifyLinear_apply]
      rfl, by rw [Complex.ofReal_im, abs_zero]; exact Real.pi_pos, by
        simp only [point, Fin.append_right, Complex.ofReal_re, sub_self, abs_zero]
        norm_num, by
        rw [realTaylor_const]
        simp only [point, Fin.append_right, sub_self, norm_zero]
        exact mul_pos (pow_pos v0 _) (Real.exp_pos _)⟩)
  rw [lift] at near
  have pair : ContinuousAt (fun w => (w, sheet.graph w)) (complexifyLinear (n + k) y) := continuousAt_id.prodMk continuous
  have ruled : ∀ᶠ w in 𝓝 (complexifyLinear (n + k) y), K sign S.context.firstBand
      (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) w (sheet.graph w) := by
    refine pair.eventually (p := fun z => K sign S.context.firstBand _ z.1 z.2) ?_
    beta_reduce
    rw [center, complexifyLinear_apply, complexifyLinear_apply]
    exact kept
  obtain ⟨chosen, recorded, same, _⟩ := recordedSheet_of_near (S := S) sheet
    (S.context.realLift (realOrdinaryGraphInput y (B.value y)), none) lift (fun _ => rfl) near ruled
  exact ⟨chosen, recorded, by rw [same]; exact center⟩

#print axioms CurveSample.near
#print axioms CurveSample.firstBand_near
#print axioms CurveSample.path_near
#print axioms recordedSheet_of_near
#print axioms testedSheet_single_near
#print axioms realSheet_recorded

end Sheets

end Hilbert16.CleanRoom

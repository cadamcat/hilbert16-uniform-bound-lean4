import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.CentreComparison
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.CleanRoom.Calculus.PathRoots
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedNativeLineJets
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorProducts
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The far curves of the tests of a family

The ordinary reference of a test and the real free logarithms of its path form a curve over the far region.
Its jets are bounded for the family, up to a power of the scale for the free logarithms, and this power
depends on the flag and the order only. The complex values of the test in the first band are the Taylor
values of the curve up to the next power of the height.
Source: `02-flags.tex:288–304,352–407,508–552`; `04-calculus.tex:46–77,95–109,825–855,889–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.PathEstimates
open scoped Topology ContDiff

open private referenceLogWithBackground_free from Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit

variable {T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C₀ : PacketCore T₀ F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The vertical jets of the free logarithms of a tuned family are bounded by one power of the scale, which
depends on the depth of the flag and on the order only.
Source: `02-flags.tex:389–424,508–552`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_freeTrace_jets (anchors : PacketRegimeWitness C₀) (A : ControlledPacketTests F b R ι)
    (order : 2 ≤ R.jetOrder) (tuned : ∀ i, TunedFreeRules (A.test i).path) (N : ℕ) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i t, (A.test i).workingAnchor - R.backstep < t →
      far.Ready (A.test i).path t → ∀ l,
        VJ N (Real.exp (crudeExponent m N m * (A.test i).path.referenceLog (F.freeNode l) t))
          (freeTrace (A.test i).path t l) (nodeSegment (A.test i).path t (F.freeNode l)) := by
  obtain ⟨K, p, K1, _, _, columns⟩ := controlledFamily_trialColumn anchors A order one_pos
  obtain ⟨floor, _, bound⟩ := (freeColumn_crude_order m N).2 F K1 p
  obtain ⟨far, common, column⟩ := columns floor
  refine ⟨far, common, fun i t cut ready l => ?_⟩
  let old := (A.test i).path
  let P := FreePath.withReferenceBackground old (fun _ => 0) contDiff_const
  have col : TrialColumn P t floor K p := column i t cut ready (fun _ => 0) contDiff_const fun l => by simp
  have real (l : Fin k) : P.referenceLog (F.freeNode l) = old.referenceLog (F.freeNode l) :=
    referenceLogWithBackground_free old _ (mem_range_self l)
  have rules : FollowsFreeRules P := ((tuned i).of_same_free (Q := P) rfl rfl (fun _ => rfl) real).follows
  have h := bound P t rules col.column.free l
  have segment : nodeSegment P t (F.freeNode l) = nodeSegment old t (F.freeNode l) := by
    unfold nodeSegment FreePath.rate
    rw [real l]
  rw [segment, real l] at h
  exact h

/-- The real jets of the free logarithms, and their Taylor remainder on their own angular segments.
Source: `02-flags.tex:389–424,508–552`; `04-calculus.tex:46–77`. -/
theorem freeLog_taylor {P : FreePath F} (rules : FollowsFreeRules P) {t : ℝ} (past : P.start < t) {l : Fin k} {M : ℕ}
    {K : ℝ} (jets : VJ (M + 1) K (freeTrace P t l) (nodeSegment P t (F.freeNode l)))
    (rate : 0 < P.rate (F.freeNode l) t) :
    (∀ a, 1 ≤ a → a ≤ M + 1 → |iteratedDeriv a (P.referenceLog (F.freeNode l)) t| ≤ K) ∧
      ∀ v ∈ nodeSegment P t (F.freeNode l),
        ‖realTaylor M (fun s => (P.referenceLog (F.freeNode l) s : ℂ)) t v - P.freeLog ((t : ℂ) + Complex.I * v) l‖ ≤
          K * |v| ^ (M + 1) := by
  let g : ℂ → ℂ := fun z => P.freeLog z l
  have entire : AnalyticOnNhd ℂ g univ := fun z _ =>
    ((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
      (FreePath.analytic_freeLog_of_followsFreeRules P rules z (mem_univ z))
  have germ : (fun s : ℝ => (P.referenceLog (F.freeNode l) s : ℂ)) =ᶠ[𝓝 t] fun s : ℝ => g s := by
    filter_upwards [Ioi_mem_nhds past] with s hs
    exact (FreePath.freeLog_ofReal P hs l).symm
  have read (a : ℕ) (one : 1 ≤ a) (high : a ≤ M + 1) (v : ℝ) (hv : v ∈ nodeSegment P t (F.freeNode l)) :
      ‖iteratedDeriv a g ((t : ℂ) + Complex.I * v)‖ ≤ K := by
    rw [← norm_verticalJet_eq_complexJet isOpen_univ entire a (mem_univ _), realJet, ← iteratedDeriv_eq_iterate]
    exact jets v hv a one high
  have centre : (0 : ℝ) ∈ nodeSegment P t (F.freeNode l) := by
    have : 0 < 8 / P.rate (F.freeNode l) t := by positivity
    exact ⟨by linarith, this⟩
  refine ⟨fun a one high => ?_, fun v hv => ?_⟩
  · have h := read a one high 0 centre
    rw [Complex.ofReal_zero, mul_zero, add_zero, ← realJet_restrict isOpen_univ entire a (mem_univ _),
      ← realJet_congr_nhds germ, congrFun (realJet_ofReal a _) t, Complex.norm_real] at h
    exact h
  · have inside (s : ℝ) (hs : s ∈ uIcc 0 v) : s ∈ nodeSegment P t (F.freeNode l) :=
      (ordConnected_Ioo.uIcc_subset centre hv) hs
    have h := holomorphic_taylor_comparison isOpen_univ entire.differentiableOn germ M (v := v) (fun _ _ => mem_univ _)
      (fun s hs => read (M + 1) (by omega) le_rfl s (inside s hs)) 0 (Nat.zero_le _)
    rw [norm_sub_rev]
    exact h

theorem lateralSign_abs_pow (sign : Bool) (a : ℕ) : |lateralSign sign ^ a| = 1 := by
  cases sign <;> simp [lateralSign, abs_pow]

theorem im_eq_signedHeight (sign : Bool) (z : ℂ) : lateralSign sign * signedHeight sign z = z.im := by
  cases sign <;> simp [lateralSign, signedHeight]

theorem place_eq (z : ℂ) : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by
  rw [mul_comm]
  exact Complex.re_add_im z

/-- The jets of a function run from one time in the direction of a sign. -/
theorem realJet_turn (f : ℝ → ℂ) (sign : Bool) (t : ℝ) (a : ℕ) :
    realJet a (fun s => f (t + lateralSign sign * s)) 0 = (lateralSign sign : ℂ) ^ a * realJet a f t := by
  have h := congrFun (realJet_rescale (fun s => f (t + s)) (lateralSign sign) a) 0
  rw [h, mul_zero]
  congr 1
  rw [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_const_add, realJet, ← iteratedDeriv_eq_iterate]
  simp only [add_zero]

/-- The Taylor value of a function run from one time in the direction of a sign. -/
theorem realTaylor_turn (f : ℝ → ℂ) (sign : Bool) (t v : ℝ) (M : ℕ) :
    realTaylor M (fun s => f (t + lateralSign sign * s)) 0 v = realTaylor M f t (lateralSign sign * v) := by
  unfold realTaylor
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [realJet_turn]
  push_cast
  ring

theorem iteratedDeriv_turn (f : ℝ → ℝ) (sign : Bool) (t : ℝ) (a : ℕ) :
    |iteratedDeriv a (fun s => f (t + lateralSign sign * s)) 0| = |iteratedDeriv a f t| := by
  have h := realJet_turn (fun s => (f s : ℂ)) sign t a
  rw [congrFun (realJet_ofReal a fun s => f (t + lateralSign sign * s)) 0, congrFun (realJet_ofReal a f) t] at h
  have h' := congrArg norm h
  rw [norm_mul, Complex.norm_real, Complex.norm_real, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, lateralSign_abs_pow, one_mul] at h'
  exact h'

/-- The curve of a test: its ordinary reference and its real free logarithms.
Source: `04-calculus.tex:46–57,95–109`. -/
def testCurve (T : PacketTest F n b R) (sign : Bool) (t s : ℝ) : Space (n + k) :=
  Fin.append (T.ordinary.real_reference (t + lateralSign sign * s)) (pathCurve T.path.freeLog sign t s)

/-- The logarithmic input of the curve is the real source of the test. -/
theorem logInput_testCurve (T : PacketTest F n b R) (sign : Bool) {t s : ℝ}
    (past : T.path.start < t + lateralSign sign * s) :
    logInput n k (testCurve T sign t s) = packetRealSourcePath T (t + lateralSign sign * s) := by
  unfold testCurve
  rw [logInput_append]
  unfold packetRealSourcePath
  congr 1
  funext l
  have h := FreePath.freeLog_ofReal T.path past l
  simp only [pathCurve]
  rw [h, Complex.ofReal_re, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- The Taylor centre along the curve of a test is the Taylor value of the branch along the test.
Source: `04-calculus.tex:825–869`. -/
theorem curveCentre_testCurve (T : PacketTest F n b R) (sign : Bool) (branch : Space (n + k) → Space q) (M : ℕ) {z : ℂ}
    (past : T.path.start < z.re) :
    curveCentre (fun x => branch (logInput n k x)) M (testCurve T sign z.re) (signedHeight sign z) =
      branchTaylor branch T M z := by
  funext i
  have near : ∀ᶠ s : ℝ in 𝓝 0, T.path.start < z.re + lateralSign sign * s := by
    have c : ContinuousAt (fun s : ℝ => z.re + lateralSign sign * s) 0 := by fun_prop
    exact c.eventually (lt_mem_nhds (by simpa using past))
  have germ : (fun s : ℝ => (branch (logInput n k (testCurve T sign z.re s)) i : ℂ)) =ᶠ[𝓝 0]
      fun s => (fun u => (branch (packetRealSourcePath T u) i : ℂ)) (z.re + lateralSign sign * s) := by
    filter_upwards [near] with s hs
    rw [logInput_testCurve T sign hs]
  change realTaylor M (fun s : ℝ => (branch (logInput n k (testCurve T sign z.re s)) i : ℂ)) 0 (signedHeight sign z) =
    realTaylor M (fun u => (branch (packetRealSourcePath T u) i : ℂ)) z.re z.im
  rw [← im_eq_signedHeight sign z, ← realTaylor_turn]
  unfold realTaylor
  exact Finset.sum_congr rfl fun a _ => by rw [realJet_congr_nhds germ a]

/-- What the records of the graph read at one target of a test.
Source: `04-calculus.tex:95–109,223–231,825–855,889–939`. -/
structure TestCurveAt (X : CentreScheme F n q) (T : PacketTest F n b R) (sign : Bool) (band : Fin m) (z : ℂ)
    (size : ℝ) : Prop where
  short : signedHeight sign z ≤ X.height
  cheap : size ^ (X.order + 1) * signedHeight sign z ≤ 1
  curve : FarCurve F X.room (Real.exp 1 * X.level) X.order X.power size (testCurve T sign z.re)
  ordinary : ∀ j : Fin n, ‖realTaylor X.order (fun s => (testCurve T sign z.re s (Fin.castAdd k j) : ℂ)) 0 (signedHeight sign z) -
    T.input z (Fin.castAdd k j)‖ < signedHeight sign z ^ X.order
  smooth : ∀ l, ContDiffAt ℝ ∞ (fun s : ℝ => (T.path.freeLog s l).re) z.re
  low : |z.im| < Real.pi
  inner : |(Complex.exp z).im| < Real.pi
  first : band.val = 0 → ∀ l, |(T.path.freeLog z l).im| < Real.pi ∧
    |(T.path.freeLog z l).re - testCurve T sign z.re 0 (Fin.natAdd n l)| < 1 / 2 ∧
      ‖realTaylor X.order (fun s => (testCurve T sign z.re s (Fin.natAdd n l) : ℂ)) 0 (signedHeight sign z) -
        T.path.freeLog z l‖ < signedHeight sign z ^ X.order * Real.exp (X.power * testCurve T sign z.re 0 (Fin.natAdd n l))

/-- The tests of a tuned family run along far curves of a recording scheme at all their far targets.
Source: `02-flags.tex:288–304,352–407,508–552`; `04-calculus.tex:46–77,95–109,825–855,889–939`. -/
theorem exists_testCurves (X : CentreScheme F n q) (anchors : PacketRegimeWitness C₀) (height : 0 < X.height)
    (level : 0 ≤ X.level) (power : crudeExponent m (X.order + 1) m ≤ X.power) (A : ControlledPacketTests F b R ι)
    (two : 2 ≤ R.jetOrder) (jet : X.order ≤ R.jetOrder) (taylor : X.order ≤ R.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) (control : OrdinaryTaylorControl A R.taylorOrder) :
    ∃ (size : ℝ) (far : RateThreshold m), 1 ≤ size ∧ CommonFar A far ∧ ∀ i sign j z,
      z ∈ ((A.test i).geometry.room sign j).domain → 0 < signedHeight sign z → far.Ready (A.test i).path z.re →
        (A.test i).ordinary.real_reference z.re ∈ X.room → TestCurveAt X (A.test i) sign j z size := by
  let size := max 1 A.commonBound
  have size1 : 1 ≤ size := le_max_left _ _
  have size0 : 0 < size := one_pos.trans_le size1
  let c₀ := A.commonBound
  have c₀0 : 0 < c₀ := A.commonBound_positive
  let D : ℝ := control.constant + control.constant * ((R.taylorOrder + 1 - (X.order + 1) : ℕ) : ℝ)
  have cc := control.constant_positive
  have D0 : 0 < D := by positivity
  obtain ⟨farJ, commonJ, traces⟩ := controlledFamily_freeTrace_jets anchors A two tuned (X.order + 1)
  obtain ⟨farF, commonF, region⟩ := controlledFamily_farFree anchors.flag_saturated A tuned
    (show 0 ≤ Real.exp 1 * X.level by positivity)
  obtain ⟨farL, commonL, floors⟩ := controlledFamily_lateFloors A 1 (show (0 : ℝ) < 1 / 100 by norm_num)
  let s₀ : ℝ := min (min X.height (1 / 2)) (min (1 / size ^ (X.order + 1)) (1 / (2 * D)))
  have s₀0 : 0 < s₀ := by positivity
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U₀, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds s₀0))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U₀
  refine ⟨size, ⟨farJ.comparisons ++ (farF.comparisons ++ (farL.comparisons ++ farU.comparisons))⟩, size1,
    commonJ.append (commonF.append (commonL.append commonU)), ?_⟩
  intro i sign j z hz upward ready base
  let T := A.test i
  let G := T.geometry
  let t := z.re
  let v := signedHeight sign z
  have v0 : 0 < v := upward
  have cut : T.workingAnchor - R.backstep < t := T.cut_lt_re_of_mem_room hz
  have past : T.path.start < t := T.path_backstep.trans_lt cut
  have readyJ : farJ.Ready T.path t := fun x hx => ready x (List.mem_append_left _ hx)
  have readyF : farF.Ready T.path t := fun x hx => ready x (List.mem_append_right _ (List.mem_append_left _ hx))
  have readyL : farL.Ready T.path t := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have readyU : farU.Ready T.path t := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  have value : |z.im| = v := by
    rw [← im_eq_signedHeight sign z, abs_mul, show |lateralSign sign| = 1 by simpa using lateralSign_abs_pow sign 1,
      one_mul, abs_of_pos v0]
  have small : v ≤ s₀ := by
    rw [← value]
    exact (roomHeight_le A hz).trans (low t (late i t cut readyU))
  have half : v ≤ 1 / 2 := small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have unit : v ≤ 1 := by linarith
  obtain ⟨error, nodes, _⟩ := floors i t past readyL
  have tame : G.error.value t ≤ 1 / 100 := (A.geometry_error_bound i t cut.le).trans error
  have rate (l : Fin m) : 0 < T.path.rate l t := one_pos.trans_le (nodes l).2
  have width : |z.im| ≤ 2 / T.path.rate j t := AngularGeometry.room_height_le G hz tame
  have start (l : Fin k) : testCurve T sign t 0 (Fin.natAdd n l) = T.path.referenceLog (F.freeNode l) t := by
    simp only [testCurve, Fin.append_right, pathCurve, mul_zero, add_zero]
    rw [FreePath.freeLog_ofReal T.path past l, Complex.ofReal_re]
  have free (l : Fin k) : (fun s : ℝ => (T.path.freeLog s l).re) =ᶠ[𝓝 t] T.path.referenceLog (F.freeNode l) := by
    filter_upwards [Ioi_mem_nhds past] with s hs
    rw [FreePath.freeLog_ofReal T.path hs l, Complex.ofReal_re]
  have freeSmooth (l : Fin k) : ContDiffAt ℝ ∞ (fun s : ℝ => (T.path.freeLog s l).re) t :=
    (T.path.referenceLog_smooth (F.freeNode l)).contDiffAt.congr_of_eventuallyEq (free l)
  have positive : 0 < m := T.path.smallestNode.pos
  have source : ContDiffAt ℝ ∞ (packetRealSourcePath T) t :=
    (realTestPath_analyticAt_backstep T ⟨0, positive⟩ rfl cut).contDiffAt
  have ordinarySmooth : ContDiffAt ℝ ∞ T.ordinary.real_reference t := by
    refine contDiffAt_pi.mpr fun l => ?_
    have h := (contDiffAt_pi.mp source) (Fin.castAdd k l)
    simpa only [packetRealSourcePath, Fin.append_left] using h
  have turn : ContDiffAt ℝ ∞ (fun s : ℝ => t + lateralSign sign * s) 0 := by fun_prop
  have at0 : t + lateralSign sign * 0 = t := by rw [mul_zero, add_zero]
  have taylorAt (l : Fin k) := freeLog_taylor (tuned i).follows past (traces i t cut readyJ l) (rate _)
  have size_le (l : Fin k) : Real.exp (crudeExponent m (X.order + 1) m * T.path.referenceLog (F.freeNode l) t) ≤
      Real.exp (X.power * testCurve T sign t 0 (Fin.natAdd n l)) := by
    rw [start l]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right power (zero_le_one.trans (nodes _).1))
  have next : v ^ (X.order + 1) < v ^ X.order := pow_lt_pow_right_of_lt_one₀ v0 (by linarith) (Nat.lt_succ_self _)
  have place := place_eq z
  refine ⟨small.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun l => ?_, freeSmooth, ?_, ?_,
    fun first l => ?_⟩
  · have h := small.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  · refine contDiffAt_pi.mpr fun l => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [testCurve, Fin.append_left]
      have h : ContDiffAt ℝ ∞ (fun s : ℝ => T.ordinary.real_reference (t + lateralSign sign * s)) 0 :=
        ContDiffAt.comp (0 : ℝ) (g := T.ordinary.real_reference) (by rw [at0]; exact ordinarySmooth) turn
      exact contDiffAt_pi.mp h l
    · simp only [testCurve, Fin.append_right, pathCurve]
      exact ContDiffAt.comp (0 : ℝ) (g := fun s : ℝ => (T.path.freeLog s l).re) (by rw [at0]; exact freeSmooth l) turn
  · simp only [testCurve, Fin.append_left, mul_zero, add_zero]
    exact base
  · have h := region i t cut readyF
    have same : (fun l => Real.exp (testCurve T sign z.re 0 (Fin.natAdd n l))) = pathFreePoint T.path t := by
      funext l
      rw [start l]
      simp only [pathFreePoint]
      rw [FreePath.freeLog_ofReal T.path past l, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [same]
    exact h
  · intro a one high l
    simp only [testCurve, Fin.append_left]
    rw [iteratedDeriv_turn (fun s => T.ordinary.real_reference s l) sign t a]
    have h := A.ordinary_jet_bound i l a (high.trans jet) t (PacketTest.real_mem_domain T cut) cut.le
    rw [congrFun (realJet_ofReal a _) t, Complex.norm_real] at h
    exact h.trans (le_max_right _ _)
  · intro a one high l
    refine le_trans ?_ (size_le l)
    simp only [testCurve, Fin.append_right, pathCurve]
    rw [iteratedDeriv_turn (fun s => (T.path.freeLog s l).re) sign t a, (free l).iteratedDeriv_eq a]
    exact (taylorAt l).1 a one (by omega)
  · -- the ordinary Taylor value
    simp only [testCurve, Fin.append_left, PacketTest.input]
    rw [realTaylor_turn (fun s => (T.ordinary.real_reference s l : ℂ)), im_eq_signedHeight]
    have h₁ := control.comparison i sign j l t z.im (by rw [place]; exact hz) cut.le
    rw [place] at h₁
    have h₂ := scalarTaylor_gap (fun s => (T.ordinary.real_reference s l : ℂ)) t z.im control.constant
      (lo := X.order + 1) (hi := R.taylorOrder + 1) (by omega) (by omega) (by rw [value]; exact unit) cc.le (fun a ha =>
        control.real_jet_bound i l a (by have := (Finset.mem_Ico.mp ha).2; omega) t (PacketTest.real_mem_domain T cut) cut.le)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h₂
    rw [value] at h₁ h₂
    have h₃ : v ^ (R.taylorOrder + 1) ≤ v ^ (X.order + 1) := pow_le_pow_of_le_one v0.le unit (by omega)
    have total := norm_add_le _ _ |>.trans (add_le_add h₁ h₂)
    rw [sub_add_sub_cancel, norm_sub_rev] at total
    have paid : D * v ≤ 1 / 2 := by
      have h := small.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    calc
      _ ≤ control.constant * v ^ (R.taylorOrder + 1) +
          control.constant * ((R.taylorOrder + 1 - (X.order + 1) : ℕ) : ℝ) * v ^ (X.order + 1) := total
      _ ≤ control.constant * v ^ (X.order + 1) +
          control.constant * ((R.taylorOrder + 1 - (X.order + 1) : ℕ) : ℝ) * v ^ (X.order + 1) := by gcongr
      _ = D * v * v ^ X.order := by dsimp only [D]; ring
      _ ≤ 1 / 2 * v ^ X.order := mul_le_mul_of_nonneg_right paid (by positivity)
      _ < v ^ X.order := by linarith [pow_pos v0 X.order]
  · rw [value]
    linarith [Real.pi_gt_three]
  · -- the last free logarithm turns by at most two
    have clock : T.path.rate T.path.smallestNode t = Real.exp t := by
      have germ : T.path.referenceLog T.path.smallestNode =ᶠ[𝓝 t] Real.exp := by
        filter_upwards [Ioi_mem_nhds past] with s hs
        exact T.path.smallest_log s hs
      unfold FreePath.rate
      rw [germ.deriv_eq, Real.deriv_exp]
    have last : j ≤ T.path.smallestNode := by
      have := T.path.smallest_last
      rw [Fin.le_def]
      omega
    have slow : Real.exp t ≤ T.path.rate j t := by
      rw [← clock]
      rcases last.eq_or_lt with h | h
      · rw [h]
      · exact (G.real_rate_order sign j j T.path.smallestNode t hz.1 h).le
    have paid : Real.exp t * |z.im| ≤ 2 := by
      rw [le_div_iff₀ (rate j)] at width
      calc _ ≤ T.path.rate j t * |z.im| := mul_le_mul_of_nonneg_right slow (abs_nonneg _)
        _ = |z.im| * T.path.rate j t := mul_comm _ _
        _ ≤ 2 := width
    rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
    have sine : |Real.sin z.im| ≤ |z.im| := Real.abs_sin_le_abs
    have := mul_le_mul_of_nonneg_left sine (Real.exp_pos z.re).le
    change Real.exp z.re * |z.im| ≤ 2 at paid
    linarith [Real.pi_gt_three]
  · -- the free logarithms in the first band
    have kept : j ≤ F.freeNode l := by
      rw [Fin.le_def]
      omega
    have own : T.path.freeLog z l = (G.determination sign j).logarithm (F.freeNode l) z :=
      ((G.determination sign j).free_identity z (G.domain_inside sign j hz) l).symm
    have order : T.path.rate (F.freeNode l) t ≤ T.path.rate j t := by
      rcases kept.eq_or_lt with h | h
      · rw [← h]
      · exact (G.real_rate_order sign j j (F.freeNode l) t hz.1 h).le
    have narrow : |z.im| * T.path.rate (F.freeNode l) t ≤ 2 := by
      rw [le_div_iff₀ (rate j)] at width
      exact (mul_le_mul_of_nonneg_left order (abs_nonneg _)).trans width
    have re := G.angular_real sign j (F.freeNode l) z kept hz
    have im := G.angular_imaginary sign j (F.freeNode l) z kept hz
    rw [← own] at re im
    refine ⟨?_, ?_, ?_⟩
    · have h₁ := abs_sub_abs_le_abs_sub (T.path.freeLog z l).im (z.im * T.path.rate (F.freeNode l) z.re)
      have h₂ : |z.im * T.path.rate (F.freeNode l) z.re| = |z.im| * T.path.rate (F.freeNode l) z.re := by
        rw [abs_mul, abs_of_pos (rate _)]
      have h₃ : G.error.value z.re * |z.im| * T.path.rate (F.freeNode l) z.re ≤ 1 / 100 * 2 := by
        rw [mul_assoc]
        exact mul_le_mul tame narrow (mul_nonneg (abs_nonneg _) (rate _).le) (by norm_num)
      rw [h₂] at h₁
      have h₄ : |z.im| * T.path.rate (F.freeNode l) z.re ≤ 2 := narrow
      linarith [Real.pi_gt_three]
    · rw [start l]
      exact (re.trans tame).trans_lt (by norm_num)
    · simp only [testCurve, Fin.append_right, pathCurve]
      rw [realTaylor_turn (fun s => ((T.path.freeLog s l).re : ℂ)), im_eq_signedHeight]
      have germ : (fun s : ℝ => ((T.path.freeLog s l).re : ℂ)) =ᶠ[𝓝 t]
          fun s => (T.path.referenceLog (F.freeNode l) s : ℂ) := (free l).mono fun s h => congrArg Complex.ofReal h
      have same : realTaylor X.order (fun s : ℝ => ((T.path.freeLog s l).re : ℂ)) z.re z.im =
          realTaylor X.order (fun s => (T.path.referenceLog (F.freeNode l) s : ℂ)) z.re z.im := by
        unfold realTaylor
        exact Finset.sum_congr rfl fun a _ => by rw [realJet_congr_nhds germ a]
      have segment : z.im ∈ nodeSegment T.path t (F.freeNode l) := by
        refine abs_lt.mp (lt_of_le_of_lt ?_ (show 2 / T.path.rate (F.freeNode l) t < 8 / T.path.rate (F.freeNode l) t from
          div_lt_div_of_pos_right (by norm_num) (rate _)))
        rw [le_div_iff₀ (rate _)]
        exact narrow
      have h := (taylorAt l).2 z.im segment
      rw [place, value] at h
      rw [same]
      refine h.trans_lt ?_
      have paid := size_le l
      simp only [testCurve, Fin.append_right, pathCurve] at paid
      calc
        _ ≤ Real.exp _ * v ^ (X.order + 1) := mul_le_mul_of_nonneg_right paid (by positivity)
        _ < Real.exp _ * v ^ X.order := mul_lt_mul_of_pos_left next (Real.exp_pos _)
        _ = _ := mul_comm _ _

#print axioms controlledFamily_freeTrace_jets
#print axioms curveCentre_testCurve
#print axioms exists_testCurves

end Hilbert16.CleanRoom

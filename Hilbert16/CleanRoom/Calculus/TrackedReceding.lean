import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Receding starts on one tracked path

A single tracked test is read as a sequence of tests on one path whose working anchors recede. The sequence has uniform
forward thresholds, and the values on its rooms approach the ordinary point.
Source: `02-flags.tex:288–294,581–634`; `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:46–77,702–711`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- The values of a strip test approach the ordinary point far out near the real axis.
Source: `04-calculus.tex:46–57,702–711`. -/
theorem StripTests.near_point {n : ℕ} {b : Space n} {ι : Type} (O : StripTests n b ι) (i : ι) {U : Set (ComplexSpace n)}
    (opened : IsOpen U) (center : (fun j => (b j : ℂ)) ∈ U) :
    ∃ u₀ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, u₀ ≤ z.re → |z.im| < δ → O.value i z ∈ U := by
  obtain ⟨r, positive, ball⟩ := Metric.isOpen_iff.mp opened _ center
  have back : Tendsto (fun u : ℝ => O.value i u) atTop (𝓝 (fun j => (b j : ℂ))) :=
    O.test_value 0 i ▸ (O.test 0 i).return_to_germ
  obtain ⟨u₀, late⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp back (r / 2) (half_pos positive))
  refine ⟨u₀, min O.width (r / (2 * O.bound)), lt_min O.width_positive (div_pos positive (mul_pos two_pos O.bound_positive)),
    fun z past thin => ball ?_⟩
  have convex : Convex ℝ (interpolationStrip O.width) := by
    have same : interpolationStrip O.width = Complex.imCLM ⁻¹' Metric.ball 0 O.width := by
      ext w
      simp [interpolationStrip, Real.norm_eq_abs]
    rw [same]
    exact (convex_ball _ _).is_linear_preimage Complex.imCLM.isLinear
  have here : z ∈ interpolationStrip O.width := thin.trans_le (min_le_left _ _)
  have real : (z.re : ℂ) ∈ interpolationStrip O.width := by
    change |(z.re : ℂ).im| < O.width
    rw [Complex.ofReal_im, abs_zero]
    exact O.width_positive
  have smooth : ∀ w ∈ interpolationStrip O.width, DifferentiableAt ℂ (O.value i) w := fun w hw =>
    O.test_value 0 i ▸ ((O.test 0 i).holomorphic w ((O.test_domain 0 i).symm ▸ hw)).differentiableAt
  have step := convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) smooth (O.slope_bound i) real here
  have distance : ‖z - (z.re : ℂ)‖ = |z.im| := by
    have : z - (z.re : ℂ) = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [distance] at step
  have small : O.bound * |z.im| < r / 2 := by
    have h := mul_lt_mul_of_pos_left (thin.trans_le (min_le_right _ _)) O.bound_positive
    have : O.bound * (r / (2 * O.bound)) = r / 2 := by
      field_simp [O.bound_positive.ne']
    rwa [this] at h
  calc dist (O.value i z) (fun j => (b j : ℂ))
      ≤ dist (O.value i z) (O.value i z.re) + dist (O.value i z.re) (fun j => (b j : ℂ)) := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add (by rw [dist_eq_norm]; exact step.trans_lt small) (late z.re past)
    _ = r := add_halves r

namespace JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {A : ControlledPacketTests F b R Unit} {O : StripTests n b Unit} {box : Set (ComplexSpace n)}

/-- One tracked test whose path is explicit from some later column on, as a sequence with receding anchors on its path.
Source: `02-flags.tex:288–294`; `03-separation.tex:91–112,1211–1287`. -/
theorem TrackedRays.exists_receding (T : TrackedRays V near A O box) {late : ℝ} (explicit : ExplicitPath (A.test ()).path late)
    (angular : A.InAngularRooms) (E : ∀ i, PacketFlagEvaluation C (A.test i)) :
    ∃ (wait : ℝ) (B : ControlledPacketTests F b R ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)), 0 ≤ wait ∧
      Tracked V near B (O.reindex fun _ => ()) box ∧ B.InAngularRooms ∧ B.UniformClockFreeThresholds ∧
      ∀ q : ℕ, (seed q).lift = (E ()).lift ∧
        PacketTestStartRestriction (A.test ()) (B.test q) ((A.test ()).geometry.commonStart + (wait + q))
          ((A.test ()).workingAnchor + (wait + q)) := by
  let A' : ControlledPacketTests F b R ℕ := A.reindex fun _ => ()
  have rooms : A'.InAngularRooms := angular.elim fun p h => ⟨p, h.1, fun _ => h.2 ()⟩
  let wait : ℝ := max 0 (late - ((A.test ()).workingAnchor - R.backstep))
  have nonneg : 0 ≤ wait := le_max_left _ _
  have past (q : ℕ) : 0 ≤ wait + q := add_nonneg nonneg q.cast_nonneg
  let a (q : ℕ) : ℝ := (A.test ()).workingAnchor + (wait + q)
  obtain ⟨cut, seed, inside, _, read, same⟩ := contextTests_reanchor_at_order (N := 0) A' rooms (fun _ => E ())
    (ordinaryTaylorAt_of_derivativeTaylor A' (Nat.zero_le _) (Nat.zero_le _)) a
    (fun q => le_add_of_nonneg_right (past q))
  have tests (q : ℕ) : PacketTestStartRestriction (A.test ()) (cut.family.test q)
      ((A.test ()).geometry.commonStart + (wait + q)) ((A.test ()).workingAnchor + (wait + q)) := by
    have start : a q - R.backstep = (A.test ()).geometry.commonStart + (wait + q) := by
      dsimp only [a]
      rw [(A.test ()).geometry_backstep]
      ring
    exact start ▸ cut.tests q
  have moved : TrackedRays V near cut.family (O.reindex fun _ => ()) box := by
    refine (T.reindex fun _ : ℕ => ()).of_later (fun q => (tests q).path) (fun q => ?_) (fun q => ?_)
    · exact (tests q).ordinary.trans (T.ordinary ())
    · change (A.test ()).workingAnchor - R.backstep ≤ _
      rw [(tests q).anchor]
      linarith [past q]
  refine ⟨wait, cut.family, seed, nonneg, { moved with explicit := fun q => ?_ }, inside, ?_, fun q => ⟨(same q).1, tests q⟩⟩
  · rw [(tests q).path, (tests q).anchor]
    refine explicit.mono ?_
    have : late - ((A.test ()).workingAnchor - R.backstep) ≤ wait := le_max_right _ _
    linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]
  · intro H _ names step paid
    have readNames : ∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1 := fun e used => by
      obtain ⟨d, member, equal⟩ := names e used
      exact ⟨d, read.threshold ▸ member, equal⟩
    obtain ⟨u₀, ready⟩ := eventually_atTop.mp (finiteFamily_eventually_ready A readNames)
    obtain ⟨N, large⟩ := exists_nat_ge (u₀ - (A.test ()).workingAnchor + (R.backstep + 1))
    refine ⟨N, fun q later u after => ?_⟩
    rw [(tests q).path]
    refine ready u ?_ ()
    rw [(tests q).anchor] at after
    have : (N : ℝ) ≤ q := by exact_mod_cast later
    linarith

/-- The values of a tracked test on its rooms lie in a prescribed neighbourhood of the ordinary point far out.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,702–711`. -/
theorem TrackedRays.values_return (T : TrackedRays V near A O box) {U : Set (ComplexSpace n)} (opened : IsOpen U)
    (center : (fun j => (b j : ℂ)) ∈ U) :
    ∃ u₀ : ℝ, ∀ sign j z, z ∈ ((A.test ()).geometry.room sign j).domain → u₀ ≤ z.re → O.value () z ∈ U := by
  obtain ⟨u₀, δ, positive, inside⟩ := O.near_point () opened center
  obtain ⟨u₁, small⟩ := eventually_atTop.mp
    (A.angularHeightModulus.tends_zero.eventually (gt_mem_nhds positive))
  exact ⟨max u₀ u₁, fun sign j z here late => inside z ((le_max_left _ _).trans late)
    ((A.angular_height_bound () sign j here).trans_lt (small z.re ((le_max_right _ _).trans late)))⟩

#print axioms StripTests.near_point
#print axioms TrackedRays.exists_receding
#print axioms TrackedRays.values_return

end JointGrowth

end Hilbert16.CleanRoom

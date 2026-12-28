import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ComparisonNonvacuity
import Hilbert16.CleanRoom.Calculus.GoodFringePoint
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.Nonvacuity
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SingleFreeControlledWitness
import Hilbert16.CleanRoom.Calculus.SingleFreeGraphUse
import Hilbert16.CleanRoom.Calculus.SingleFreeSourceRooms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.RequestRooms.AngularRooms
/-!
# A provisional background and the background at the actual root

The single-free-scale family has an empty ordinary input and a zero real background.
Its provisional angular background is a high even power of the imaginary parameter.
The free logarithm and the angular regions are the same as for the zero background.
At cofinally many targets, the comparison of a chart with zero old backgrounds reads
zero on the actual sheet. The hypotheses on the chart and its comparison are explicit
in `reference_background_varies`; the family and its admissions are constructed here.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,795–812,839–855,1068–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Acceptance

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

private def verticalPower (p : ℕ) (z : ℂ) : ℂ := (z.im : ℂ) ^ p

private theorem verticalPower_smooth (p : ℕ) {s : ℕ∞ω} : ContDiff ℝ s (verticalPower p) :=
  (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).pow p

private theorem iteratedDeriv_ofReal_power (p a : ℕ) (u : ℝ) :
    iteratedDeriv a (fun x : ℝ => (x : ℂ) ^ p) u =
      Complex.ofReal (iteratedDeriv a (fun x : ℝ => x ^ p) u) := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
    have real : iteratedDeriv a (fun x : ℝ => x ^ p) =
        fun x => (p.descFactorial a : ℝ) * x ^ (p - a) := by
      funext x
      exact iteratedDeriv_pow p a
    have complex : iteratedDeriv a (fun x : ℝ => (x : ℂ) ^ p) =
        fun x => (((p.descFactorial a : ℝ) * x ^ (p - a) : ℝ) : ℂ) := by
      funext x
      rw [ih, real]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, complex, real]
    have derivative := ((hasDerivAt_id u).pow (p - a)).const_mul (p.descFactorial a : ℝ)
    exact derivative.ofReal_comp.deriv.trans (congrArg Complex.ofReal derivative.deriv.symm)

private theorem realJet_zero (a : ℕ) (u : ℝ) : realJet a (fun _ : ℝ => (0 : ℂ)) u = 0 := by
  simp [realJet, ← iteratedDeriv_eq_iterate]

private def powerBackground (N p : ℕ) (order : N < p) : ControlledBackground N where
  domain := {z | |z.im| < 1}
  domain_open := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  reference := fun _ => 0
  value := verticalPower p
  smooth := (verticalPower_smooth p).contDiffOn
  reference_smooth := contDiff_const
  constant := (p : ℝ) ^ p
  constant_positive := pow_pos (by exact_mod_cast (show 0 < p by omega)) _
  comparison := by
    intro a ha u v hv
    have width : |v| < 1 := by
      change |((u : ℂ) + Complex.I * (v : ℂ)).im| < 1 at hv
      simpa using hv
    have zeroTaylor : realTaylor N (fun _ => 0) u = fun _ => 0 := by
      funext w
      simp [realTaylor, realJet_zero]
    have onVertical : (fun w : ℝ => verticalPower p ((u : ℂ) + Complex.I * (w : ℂ))) =
        fun w : ℝ => (w : ℂ) ^ p := by
      funext w
      simp [verticalPower]
    rw [zeroTaylor, realJet_zero, sub_zero, onVertical]
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    rw [iteratedDeriv_ofReal_power, iteratedDeriv_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (p.descFactorial a : ℝ)), abs_pow]
    have leCoeff : (p.descFactorial a : ℝ) ≤ (p : ℝ) ^ p := by
      have lower : (p.descFactorial a : ℝ) ≤ (p : ℝ) ^ a := by
        exact_mod_cast p.descFactorial_le_pow a
      exact lower.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega))
    exact mul_le_mul leCoeff (pow_le_pow_of_le_one (abs_nonneg _) width.le (by omega))
      (pow_nonneg (abs_nonneg _) _) (by positivity)
  real_jet_bound := by
    intros
    simp [realJet_zero]

private def powerGeometry {P : FreePath singleFreeSignature} (G : AngularGeometry P) (p : ℕ) :
    AngularGeometry P :=
  let determination (sign : Bool) (j : Fin 1) : BandDetermination P :=
    { G.determination sign j with
      background := fun z _ => verticalPower p z
      background_smooth := (contDiff_pi.mpr fun _ => verticalPower_smooth p).contDiffOn
      dependency_identity := fun _ _ i absent => (absent ⟨i, rfl⟩).elim }
  { G with determination := determination }

variable {b : Space 0} {W : PacketRequest 1 0 1 b}

private def powerReference (A : ControlledPacketTests singleFreeSignature b W Unit)
    (zeroReference : ∀ i u l, (A.test i).path.referenceBackground u l = 0)
    (width : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < 1)
    (p : ℕ) (order : W.taylorOrder < p) : ControlledPacketTests singleFreeSignature b W Unit :=
  let control := powerBackground W.taylorOrder p order
  { A with
    test := fun i => { A.test i with geometry := powerGeometry (A.test i).geometry p }
    commonBound := max A.commonBound control.constant
    commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
    ordinary_jet_bound := fun i j a ha u hu hf => (A.ordinary_jet_bound i j a ha u hu hf).trans (le_max_left _ _)
    backgroundControl := fun _ _ _ _ => control
    background_domain := fun i sign j _ z hz => width i sign j z hz.1
    background_value := fun _ _ _ _ _ _ => rfl
    background_reference := fun i _ _ l u => by
      change (0 : ℂ) = ((A.test i).path.referenceBackground u l : ℂ)
      rw [zeroReference, Complex.ofReal_zero]
    background_bound := fun _ _ _ _ => le_max_right _ _
    geometry_bound := fun i => (A.geometry_bound i).trans (le_max_left _ _) }

variable {Tag : Type} {q : ℕ} {root : Space q}
  {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 q b root}
  {system : RealSquarePacketSystem P} {room : PacketRealImplicitRoom system}
  {branch : RealOrdinaryBranch room.problem}

private theorem powerReference_admitted (A : ControlledPacketTests singleFreeSignature b W Unit)
    (zeroReference : ∀ i u l, (A.test i).path.referenceBackground u l = 0)
    (width : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < 1)
    (p : ℕ) (order : W.taylorOrder < p) (admitted : AdmittedFamily branch A) :
    AdmittedFamily branch (powerReference A zeroReference width p order) := by
  obtain ⟨angles, _, _, reference, paths, tuned, -, explicit, -⟩ := admitted
  refine ⟨?_, ?_, emptyOrdinary_controls W _, ?_, paths, tuned, slowForward_of_empty _, explicit,
    floorAfterStarts_of_le_one le_rfl _⟩
  · obtain ⟨side, weight, rooms⟩ := angles
    exact ⟨side, weight, fun i => rooms i⟩
  · exact (powerReference A zeroReference width p order).cap_control
  · exact reference

/-- A zero-background chart admits a provisional angular realization that differs from
an actual zero-background family on cofinally many common ready samples. Both families
are constructed, including the comparison of their input, clock and ready regions.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,795–812,1068–1076`. -/
theorem distinct_reference_family (branch : RealOrdinaryBranch room.problem)
    (W : PacketRequest 1 0 1 b) (joins : ∀ j, W.maximumJoinEpsilon j ≤ 1 / 2)
    (realZero : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (old : ∀ t : ℝ, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ system.context.freeDomain) :
    ∃ (A : ControlledPacketTests singleFreeSignature b W Unit)
      (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A ⟨[]⟩),
      AdmittedFamily branch A ∧ ∃ᶠ t : ℝ in atTop, ∃ z : ℂ, z.re = t ∧
        ChartTarget system.context.freeDomain A ⟨[]⟩ () z ∧
        ChartTarget system.context.freeDomain B.actual ⟨[]⟩ () z ∧
        z ∈ usablePacketBand (B.actual.test ()) true 0 ∧
        (((B.actual.test ()).geometry.determination true 0).background z 0) = 0 ∧
        (((A.test ()).geometry.determination true 0).background z 0) ≠ 0 := by
  obtain ⟨i, G, order, weight, join, angular, background, width⟩ := singleFreeSourceRooms W joins
  let original := singleFreeConstantFamily W G order weight join background width
  let p := 2 * (W.taylorOrder + 1)
  have retained (sign : Bool) (j : Fin 1) :
      ((original.test ()).geometry.room sign j).domain ⊆ (G.room sign j).domain :=
    fun _ hz => G.restrictStart_domain_subset
      (max (singleFreePath i).anchor G.commonStart + W.backstep + 1 - W.backstep)
      (by linarith [le_max_right (singleFreePath i).anchor G.commonStart]) hz
  have fits (sign : Bool) (j : Fin 1) (z : ℂ)
      (hz : z ∈ ((original.test ()).geometry.room sign j).domain) : |z.im| < 1 :=
    width sign j z (retained sign j hz)
  let A := powerReference original (fun _ _ _ => rfl) (fun _ => fits) p (by dsimp [p]; omega)
  let B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A ⟨[]⟩ := {
    actual := original
    free_log_eq := fun _ _ _ => rfl
    ordinary_eq := fun _ => rfl
    free_anchor_eq := fun _ => rfl
    uncapped_anchor_eq := fun _ => rfl
    anchor_le := fun _ => le_rfl
    real_background_eq := fun _ _ _ _ => rfl
    ready := fun _ _ h => ⟨h.1.1, h.1.2⟩ }
  refine ⟨A, B, powerReference_admitted original _ _ _ _
    (singleFree_family_admission W G branch order weight join background width angular realZero
      fun t _ => old t), ?_⟩
  have oldRoom := singleFree_actual_times system.contextData.regime
  apply (oldRoom.and_eventually ((ChartTarget.eventually_real (CommonFar.nil (A := A)) ()
    system.context.freeDomain).and
    (eventually_gt_atTop ((B.actual.test ()).workingAnchor - W.backstep)))).mono
  rintro t ⟨oldInput, readyAt, late⟩
  have oldFree : packetFreeInput (packetRealSourcePath (A.test ()) t) ∈ system.context.freeDomain := by
    change packetFreeInput (packetRealSourcePath (original.test ()) t) ∈ system.context.freeDomain
    rw [singleFree_family_realInput W G order weight join background width t]
    exact oldInput
  have ready := readyAt oldFree
  have actual := B.target ready
  let z := atHeight true t (((B.actual.test ()).geometry.room true 0).good t)
  obtain ⟨re, _, band, height⟩ := goodPoint (B.actual.test ()) true 0 late
  refine ⟨z, re, ChartTarget.of_re re ready, ChartTarget.of_re re actual, band,
    background true 0 0 z (retained true 0 band.1), ?_⟩
  change (z.im : ℂ) ^ p ≠ 0
  have im : z.im ≠ 0 := by
    intro zero
    change 0 < signedHeight true z at height
    simp [signedHeight, zero] at height
  exact pow_ne_zero p (by exact_mod_cast im)

/-- Compare a chart with zero old backgrounds on an admitted reference family with a
nonzero angular Taylor realization. At cofinally many ready columns the actual frame is
zero on its good contour, and the provisional background is nonzero on its good contour.
The real and lifted old backgrounds of the chart are given.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,795–812,839–855,1068–1087`. -/
theorem reference_background_varies (graph : LiftedImplicitGraph system room branch)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) {broadOrder identify : ℕ}
    (marking : ComparisonMarking singleFreeSignature b graph.Lift)
    (compare : ComparisonPacketRequests graph broadOrder identify marking packet)
    (box : OrdinaryRoom 0 b) (accuracy r : ℕ)
    (realZero : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (liftedZero : ∀ sign j l rep y, y ∈ (system.context.background sign j l).domain rep →
      (system.context.background sign j l).value rep y = 0)
    (old : ∀ t : ℝ, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ system.context.freeDomain) :
    ∃ (W : PacketRequest 1 0 1 b) (A : ControlledPacketTests singleFreeSignature b W Unit)
      (far : RateThreshold 1) (samples : GraphPacketSamples graph packet A far
        (fun i => marking.band (A.test i)) (fun i => marking.terminal (A.test i))),
      AdmittedFamily branch A ∧ ∃ᶠ t : ℝ in atTop, ∃ z : ℂ, z.re = t ∧
        ChartTarget system.context.freeDomain A far () z ∧
        z ∈ usablePacketBand (samples.family.actual.test ()) true 0 ∧
        ((samples.frame.evaluation ()).background true 0 0).jet [] z = 0 ∧
        (((samples.family.actual.test ()).geometry.determination true 0).background z 0) = 0 ∧
        ∃ w : ℂ, w.re = t ∧ w ∈ usablePacketBand (A.test ()) true 0 ∧
          (((A.test ()).geometry.determination true 0).background w 0) ≠ 0 := by
  let demand : PacketRequest 1 0 1 b :=
    { PacketRequest.empty box with
      maximumJoinEpsilon := fun _ => 1 / 2
      maximumJoinEpsilon_positive := fun _ => by norm_num }
  have domain : OrdinaryRequirementsAtGerm demand := by
    simp [OrdinaryRequirementsAtGerm, demand, PacketRequest.empty]
  obtain ⟨W, N, prepared, serve⟩ := compare demand accuracy r domain
  have joins (j : Fin 1) : W.maximumJoinEpsilon j ≤ 1 / 2 :=
    prepared.1.1.1.2.2.2.2.2.1 j
  obtain ⟨i, G, order, weight, join, angular, background, width⟩ := singleFreeSourceRooms W joins
  let original := singleFreeConstantFamily W G order weight join background width
  let p := 2 * (W.taylorOrder + 1)
  have fits (sign : Bool) (j : Fin 1) (z : ℂ)
      (hz : z ∈ ((original.test ()).geometry.room sign j).domain) : |z.im| < 1 :=
    width sign j z (G.restrictStart_domain_subset
      (max (singleFreePath i).anchor G.commonStart + W.backstep + 1 - W.backstep)
      (by linarith [le_max_right (singleFreePath i).anchor G.commonStart]) hz)
  let A := powerReference original (fun _ _ _ => rfl) (fun _ => fits) p (by dsimp [p]; omega)
  have admitted : AdmittedFamily branch A :=
    powerReference_admitted original _ _ _ _
      (singleFree_family_admission W G branch order weight join background width angular realZero
      fun t _ => old t)
  obtain ⟨far, radius, C, c, small, samples, common, _, _, _, _⟩ := serve Unit A admitted
  refine ⟨W, A, far, samples, admitted, ?_⟩
  have oldRoom := singleFree_actual_times system.contextData.regime
  apply (oldRoom.and_eventually ((ChartTarget.eventually_real common () system.context.freeDomain).and
    ((eventually_gt_atTop ((samples.family.actual.test ()).workingAnchor - W.backstep)).and
      (eventually_gt_atTop ((A.test ()).workingAnchor - W.backstep))))).mono
  rintro t ⟨oldInput, readyAt, late, refLate⟩
  have oldFree : packetFreeInput (packetRealSourcePath (A.test ()) t) ∈ system.context.freeDomain := by
    change packetFreeInput (packetRealSourcePath (original.test ()) t) ∈ system.context.freeDomain
    rw [singleFree_family_realInput W G order weight join background width t]
    exact oldInput
  have referenceReady := readyAt oldFree
  have actualReady := samples.family.target referenceReady
  let z := atHeight true t (((samples.family.actual.test ()).geometry.room true 0).good t)
  obtain ⟨re, _, band, height⟩ := goodPoint (samples.family.actual.test ()) true 0 late
  have ready := ChartTarget.of_re re referenceReady
  have value := GraphPacketSamples.background_zero graph samples band height.le
    (ChartTarget.of_re re actualReady) (liftedZero true 0 0)
  have actual := (samples.frame.evaluation ()).background_identity true 0 0 z band.1
  let w := atHeight true t (((A.test ()).geometry.room true 0).good t)
  obtain ⟨refRe, _, refBand, refHeight⟩ := goodPoint (A.test ()) true 0 refLate
  refine ⟨z, re, ready, band, value, actual.symm.trans value, w, refRe, refBand, ?_⟩
  change (w.im : ℂ) ^ p ≠ 0
  have im : w.im ≠ 0 := by
    intro zero
    change 0 < signedHeight true w at refHeight
    simp [signedHeight, zero] at refHeight
  exact pow_ne_zero p (by exact_mod_cast im)

#print axioms distinct_reference_family
#print axioms reference_background_varies

end Hilbert16.CleanRoom.Acceptance

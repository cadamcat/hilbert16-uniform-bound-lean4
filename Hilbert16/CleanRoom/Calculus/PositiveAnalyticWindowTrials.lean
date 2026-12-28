import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Trials through the inputs of an analytic-operation window

The ordinary jets of the reference test at the real column and its complex value at the target are
the data for a trial of the chart. The real references of a carried family identify the background
jets of the trial with the reference backgrounds of the original path.
Source: `04-calculus.tex:46–57,663–709,729–786,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The ordinary trial strip fits the angular targets once the speeds are large enough.
The threshold uses the actual rates and the common angular width constant. -/
theorem exists_windowTrial_heightGate (A : ControlledPacketTests F b R ι) {height : ℝ}
    (positive : 0 < height) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i sign band z, z ∈ usablePacketBand (A.test i) sign band →
        gate.Ready (A.test i).path z.re → |z.im| ≤ height := by
  let gate : RateThreshold m := ⟨(List.finRange m).map fun j => (.speed j, A.commonBound / height)⟩
  refine ⟨gate, ?_, fun i sign band z usable ready => ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact Or.inr (Or.inl ⟨j, rfl⟩)
  let T := A.test i
  have rate : A.commonBound / height ≤ T.path.rate band z.re :=
    ready (.speed band, A.commonBound / height)
      (List.mem_map.mpr ⟨band, List.mem_finRange band, rfl⟩)
  have ratePos : 0 < T.path.rate band z.re :=
    (div_pos A.commonBound_positive positive).trans_le rate
  have width : T.geometry.constant ≤ height * T.path.rate band z.re := by
    rw [mul_comm]
    exact (A.geometry_bound i).trans ((div_le_iff₀ positive).mp rate)
  exact (T.geometry.angular_width sign band z usable.1).trans ((div_le_iff₀ ratePos).mpr width)

/-- Every target past a cut uses a real ordinary reference in the larger request room.
Fitting that room into the real trial neighbourhood works for every selected target at once. -/
theorem windowTrial_reference_mem (T : PacketTest F n b R) (first : Fin m)
    (zero : first.val = 0) {N : Set (Space n)}
    (fit : R.ordinary.larger ⊆ {x | (fun j => (x j).re) ∈ N})
    {u : ℝ} (past : T.workingAnchor - R.backstep < u) : T.ordinary.real_reference u ∈ N := by
  have range := T.room_ordinary_range (T.root_ray_of_cut_lt first zero true past)
  rw [T.ordinary.real_agreement u range.1] at range
  have real := fit range.2
  simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using real

/-- At a column strictly past the original cut, the background jets on an earlier prepared path agree with the
chart's background jets along the original ordinary reference. The preparation keeps the free functions and
the reference backgrounds on the forward ray. -/
theorem windowReferenceBackgroundJets (A : ControlledPacketTests F b R ι) (references : FrameReferences C A)
    (i : ι) (P : FreePath F) (free : P.freeLog = (A.test i).path.freeLog)
    (backgrounds : EqOn P.referenceBackground (A.test i).path.referenceBackground
      (Ioi ((A.test i).workingAnchor - R.backstep)))
    {u : ℝ} (past : (A.test i).workingAnchor - R.backstep < u) (l : Fin m) (e : ℕ) :
    realJet e (fun t => (C.realBackgroundFunction (freePathInput P (A.test i).ordinary.real_reference t) l : ℂ)) u =
      realJet e (fun t => (P.referenceBackground t l : ℂ)) u := by
  apply Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds
  filter_upwards [Ioi_mem_nhds past] with t late
  have point : freePathInput P (A.test i).ordinary.real_reference t = packetRealSourcePath (A.test i) t := by
    simp only [freePathInput, packetRealSourcePath, free]
  rw [point]
  exact congrArg (fun x : Space m => (x l : ℂ)) ((references i t late).2.symm.trans (backgrounds late).symm)

/-- On each bounded window about the original anchors, the target heights and
the positive ordinary jets of the actual references have a common modulus.
Source: `04-calculus.tex:48–57,675–687,746–786`. -/
theorem windowTrial_slow_of_realReference {order J targetOrder : ℕ} {M E : ℝ} {N : Set (Space n)}
    {A : ControlledPacketTests F b R ι} {κ : Type} (data : TargetData C order J M E N A κ)
    (control : OrdinaryTaylorControl A targetOrder) (orders : J + 2 ≤ targetOrder)
    (curve : ∀ a, data.curve a = (A.test (data.member a)).ordinary.real_reference) :
    data.Slow := by
  intro L
  let jets := control.smallJets L
  let height := A.angularHeightModulus
  let modulus : VanishingModulus := {
    value := fun u => height.value u + jets.value u
    nonnegative := fun u => add_nonneg (height.nonnegative u) (jets.nonnegative u)
    tends_zero := by simpa only [add_zero] using height.tends_zero.add jets.tends_zero }
  refine ⟨modulus, fun a close => ⟨?_, ?_⟩⟩
  · exact (A.angular_height_bound (data.member a) (data.sign a) (data.band a) (data.usable a).1).trans
      (le_add_of_nonneg_right (jets.nonnegative _))
  · intro e positive cap j
    have past := (A.test (data.member a)).cut_lt_re_of_mem_room (data.usable a).1
    have real := (A.test (data.member a)).root_ray_of_cut_lt C.firstBand C.firstBand_zero true past
    have h := control.positive_jet_small L (data.member a) j e positive (cap.trans orders)
      (data.point a).re ((A.test (data.member a)).room_ordinary_range real).1 past.le close
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
    rw [curve a]
    exact h.trans (le_add_of_nonneg_left (height.nonnegative _))

/-- A carried Taylor-controlled family gives trials which hit its actual inputs at upward band points
of small height. The admissible lower ends come before the points and after the cuts. The ordinary
jets at the target columns have one vanishing modulus, as on a fixed window about the anchors. -/
theorem exists_windowTrials (A : ControlledPacketTests F b R ι) (references : FrameReferences C A)
    {near room : Set (ComplexSpace n)} {N : Set (Space n)} (trials : TargetTrialsIn C near room N)
    {order J : ℕ} (orders : order ≤ J) (control : OrdinaryTaylorControl A (J + 2)) :
    ∃ height : ℝ, 0 < height ∧
      ∀ {κ : Type} (member : κ → ι) (sign : κ → Bool) (band : κ → Fin m) (point : κ → ℂ) (lower : κ → ℝ),
        (∀ a, point a ∈ usablePacketBand (A.test (member a)) (sign a) (band a)) →
        (∀ a, 0 < signedHeight (sign a) (point a)) →
        (∀ a, (A.test (member a)).workingAnchor - R.backstep ≤ lower a) →
        (∀ a, lower a < (point a).re) →
        (∀ a, (A.test (member a)).ordinary.real_reference (point a).re ∈ N) →
        (∀ a, |(point a).im| ≤ height) →
        (∃ μ : VanishingModulus, ∀ a j e, 0 < e → e ≤ J + 2 →
          ‖realJet e (fun t => ((A.test (member a)).ordinary.real_reference t j : ℂ)) (point a).re‖ ≤
            μ.value (point a).re) →
        ∃ X : FrameTrials C near order (A.reindex member), X.box ⊆ room ∧
          X.sign = sign ∧ X.band = band ∧ X.point = point ∧ X.start = lower ∧
          (∀ start, X.tests.SlowAfter start) ∧ (∀ a, X.input a = (A.test (member a)).input (point a)) := by
  obtain ⟨height, positive, make⟩ := trials order J orders control.constant control.constant
    control.constant_positive control.constant_positive.le
  refine ⟨height, positive, fun {κ} member sign band point lower usable upward after before ordinary small slow => ?_⟩
  let T (a : κ) := A.test (member a)
  have cut (a : κ) : (T a).workingAnchor - R.backstep < (point a).re := (after a).trans_lt (before a)
  have normJet (a : κ) (e : ℕ) (j : Fin n) :
      ‖realJet e (fun t => ((T a).ordinary.real_reference t j : ℂ)) (point a).re‖ =
        |iteratedDeriv e (fun t => (T a).ordinary.real_reference t j) (point a).re| := by
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
  let data : TargetData C order J control.constant control.constant N A κ := {
    member := member
    sign := sign
    band := band
    point := point
    curve := fun a => (T a).ordinary.real_reference
    target := fun a => (T a).ordinary.value (point a)
    lower := lower
    usable := usable
    upward := upward
    before := before
    after := after
    ray := fun a t late => by
      have h := (C.real_domain_product _).mp ((references (member a) t ((after a).trans_lt late)).1)
      simpa only [packetRealSourcePath, Fin.append_right] using h.2
    smooth := fun a => by
      have h : ContDiffAt ℝ ∞ (packetRealSourcePath (T a)) (point a).re :=
        (realTestPath_analyticAt_backstep (T a) C.firstBand C.firstBand_zero (cut a)).contDiffAt
      refine contDiffAt_pi.mpr fun j => ?_
      simpa only [packetRealSourcePath, Fin.append_left] using (contDiffAt_pi.mp h) (Fin.castAdd k j)
    value := ordinary
    jets := fun a e _ cap j => by
      rw [← normJet a e j]
      have ray := (T a).root_ray_of_cut_lt C.firstBand C.firstBand_zero true (cut a)
      exact control.real_jet_bound (member a) j e cap (point a).re
        ((T a).room_ordinary_range ray).1 (cut a).le
    error := fun a j => by
      have place : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
        rw [mul_comm]
        exact Complex.re_add_im (point a)
      have h := control.comparison (member a) (sign a) (band a) j (point a).re (point a).im
        (by rw [place]; exact (usable a).1) (cut a).le
      rwa [place] at h
    background := fun a l e _ => windowReferenceBackgroundJets A references (member a) (T a).path rfl
      (fun _ _ => rfl) (cut a) l e }
  obtain ⟨μ, jet⟩ := slow
  let σ : VanishingModulus := {
    value := fun u => A.angularHeightModulus.value u + μ.value u
    nonnegative := fun u => add_nonneg (A.angularHeightModulus.nonnegative u) (μ.nonnegative u)
    tends_zero := by simpa using A.angularHeightModulus.tends_zero.add μ.tends_zero }
  have slowAll : data.SlowAll := by
    refine ⟨σ, fun a => ⟨?_, fun e pos cap j => ?_⟩⟩
    · exact (A.angular_height_bound (member a) (sign a) (band a) (usable a).1).trans
        (le_add_of_nonneg_right (μ.nonnegative _))
    · change |iteratedDeriv e (fun t => (T a).ordinary.real_reference t j) (point a).re| ≤ σ.value (point a).re
      rw [← normJet a e j]
      exact (jet a j e pos cap).trans (le_add_of_nonneg_left (A.angularHeightModulus.nonnegative _))
  obtain ⟨X, box, signs, bands, points, starts, allSlow, -, input, -⟩ := make A κ data slowAll small
  exact ⟨X, box, signs, bands, points, starts, allSlow, input⟩

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_windowTrials
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.windowReferenceBackgroundJets
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_windowTrial_heightGate
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.windowTrial_reference_mem
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.windowTrial_slow_of_realReference

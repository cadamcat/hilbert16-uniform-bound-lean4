import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OrdinaryImage
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.StripOrdinarySwap
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.MoveCoverage
import Hilbert16.CleanRoom.Transport
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.RequestRooms.AngularRooms
/-! # The frame of a chart along a change of its ordinary coordinates

A real affine change of the ordinary coordinates carries the trials of the new chart to trials of the
old one, over the same free paths. The old chart serves its frame there, and the same paths, rooms and
determinations serve the new chart, with its own ordinary tests.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,1089–1137`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l} {ι : Type}

namespace OrdinaryImage

variable (M : OrdinaryImage b c)

/-- The change of the real independent coordinates. -/
def input (k : ℕ) (x : Space (l + k)) : Space (n + k) :=
  Fin.append (M.real fun j => x (Fin.castAdd k j)) fun j => x (Fin.natAdd l j)

/-- The change of the complex independent coordinates. -/
def complexInput (k : ℕ) (x : ComplexSpace (l + k)) : ComplexSpace (n + k) :=
  Fin.append (M.complex fun j => x (Fin.castAdd k j)) fun j => x (Fin.natAdd l j)

theorem complexInput_real (x : Space (l + k)) :
    M.complexInput k (fun j => (x j : ℂ)) = fun j => (M.input k x j : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [complexInput, input, Fin.append_left]
    exact congrFun (M.complex_real fun j => x (Fin.castAdd k j)) i
  · simp only [complexInput, input, Fin.append_right]

theorem complexInput_append (z : ComplexSpace l) (s : ComplexSpace k) :
    M.complexInput k (Fin.append z s) = Fin.append (M.complex z) s := by
  simp only [complexInput, Fin.append_left, Fin.append_right]

theorem input_freePath (P : FreePath F) (x : ℝ → Space l) (t : ℝ) :
    M.input k (freePathInput P x t) = freePathInput P (fun t => M.real (x t)) t := by
  simp only [input, freePathInput, Fin.append_left, Fin.append_right]

end OrdinaryImage

/-- One chart is the pullback of another along a real affine change of the ordinary coordinates, as
far as its frame is read: its real room, its real lift, its logarithms and its backgrounds.
Source: `04-calculus.tex:95–127,1089–1137`. -/
structure FramePull (M : OrdinaryImage b c) (K : PacketCore Tag F n b) (Z : PacketCore Tag F l c) : Prop where
  domain : ∀ x, x ∈ Z.realDomain ↔ M.input k x ∈ K.realDomain
  lift : ∀ x, Z.realLift x = K.realLift (M.input k x)
  logarithm : ∀ sign j i, Stage.localPullback (M.complexInput k) (K.logarithm sign j i) (Z.logarithm sign j i)
  background : ∀ sign j i, Stage.localPullback (M.complexInput k) (K.background sign j i) (Z.background sign j i)

namespace FramePull

variable {M : OrdinaryImage b c} {K : PacketCore Tag F n b} {Z : PacketCore Tag F l c}

/-- The real backgrounds of the two charts agree along the change of coordinates. -/
theorem realBackground (p : FramePull M K Z) {x : Space (l + k)} (hx : x ∈ Z.realDomain) (i : Fin m) :
    Z.realBackgroundFunction x i = K.realBackgroundFunction (M.input k x) i := by
  have hy := (p.domain x).mp hx
  have bands : Z.firstBand = K.firstBand := Fin.ext (Z.firstBand_zero.trans K.firstBand_zero.symm)
  let r := Z.realBackground x hx i
  obtain ⟨u, same⟩ := (p.background true Z.firstBand i).1 r.representative _ r.contains
  have value : r.value = u.value := same.self_of_nhds
  let v := K.realBackground _ hy i
  have agree : u.value = v.value := by
    have key : ∀ (j : Fin m) (_ : j = K.firstBand) (y : ComplexSpace (n + k)) (_ : y = fun a => (M.input k x a : ℂ))
        (u : RepresentativeAt (K.background true j i) (K.realLift (M.input k x)) y), u.value = v.value := by
      rintro _ rfl _ rfl u
      exact (K.background true K.firstBand i).overlap u.representative v.representative
        (u.same_lift.trans v.same_lift.symm) ⟨u.contains, v.contains⟩
    exact key Z.firstBand bands _ (M.complexInput_real x)
      ⟨u.representative, u.contains, u.same_lift.trans (r.same_lift.trans (p.lift x))⟩
  have h : ((Z.realBackgroundFunction x i : ℝ) : ℂ) = ((K.realBackgroundFunction (M.input k x) i : ℝ) : ℂ) := by
    rw [← Z.realBackground_identity x hx i, ← K.realBackground_identity _ hy i]
    exact value.trans agree
  exact Complex.ofReal_injective h

/-- The trials of the new chart are carried to trials of the old chart. -/
def trials (p : FramePull M K Z) {near : Set (ComplexSpace n)} {near' : Set (ComplexSpace l)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {A : ControlledPacketTests F b₁ R₁ ι}
    (X : FrameTrials Z near' order A) (held : X.box ⊆ M.complex ⁻¹' near) : FrameTrials K near order A where
  tests := X.tests.image M
  box := M.complex '' X.box
  box_compact := X.box_compact.image M.complex_continuous
  box_near := image_subset_iff.mpr held
  range i z hz := ⟨_, X.range i (X.tests.half_subset hz), rfl⟩
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow.image M
  real_room i t past := by
    have h := (p.domain _).mp (X.real_room i t past)
    rwa [M.input_freePath] at h
  background_jets i r a small := by
    refine Eq.trans ?_ (X.background_jets i r a small)
    have germ : (fun t : ℝ => (K.realBackgroundFunction
        (freePathInput (A.test i).path ((X.tests.image M).reference i) t) r : ℂ)) =ᶠ[𝓝 (X.point i).re]
        fun t : ℝ => (Z.realBackgroundFunction (freePathInput (A.test i).path (X.tests.reference i) t) r : ℂ) := by
      filter_upwards [eventually_gt_nhds (X.start_before i)] with t past
      rw [p.realBackground (X.real_room i t past), M.input_freePath]
      rfl
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact germ.iteratedDeriv_eq a

/-- A trial served with a lead is carried to a trial of the old chart served with the lead. -/
theorem trials_servedWith (p : FramePull M K Z) {near : Set (ComplexSpace n)} {near' : Set (ComplexSpace l)}
    {order n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {A : ControlledPacketTests F b₁ R₁ ι}
    {X : FrameTrials Z near' order A} {held : X.box ⊆ M.complex ⁻¹' near} {far : RateThreshold m} {lead : ℝ}
    {i : ι} (h : X.ServedWith far lead i) : (p.trials X held).ServedWith far lead i :=
  ⟨h.1, h.2.imp (fun room => room) fun ⟨step, ls, leads⟩ => ⟨step, ls, ⟨leads.1, leads.2.1, leads.2.2.1, leads.2.2.2.1.image M,
    fun t ht => by
      have hz := (p.domain _).mp (leads.2.2.2.2 t ht)
      rwa [M.input_freePath] at hz⟩⟩⟩

/-- The evaluation of the frame of the old chart on a member gives the evaluation of the new frame on
the member with the other ordinary test. Source: `04-calculus.tex:95–127,223–241,1089–1137`. -/
theorem exists_seed (p : FramePull M K Z) {W : PacketRequest m l k c} {room : OrdinaryRoom n b}
    {T : PacketTest F n b (PacketRequest.relocate W room)} {O : OrdinaryTest l c W.jetOrder}
    (range : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → z ∈ O.domain ∧ O.value z ∈ W.ordinary.larger)
    (start : O.start ≤ T.workingAnchor - W.backstep)
    (image : ∀ z, T.ordinary.value z = M.complex (O.value z)) (e : PacketFlagEvaluation K T) :
    ∃ e' : PacketFlagEvaluation Z (swapOrdinary T O range start), e'.lift = e.lift := by
  let T' := swapOrdinary T O range start
  have input (z : ℂ) : T.input z = M.complexInput k (T'.input z) := by
    change Fin.append (T.ordinary.value z) _ = M.complexInput k (Fin.append (O.value z) _)
    rw [M.complexInput_append, image]
    rfl
  have cont (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T'.geometry.room sign j).domain) :
      ContinuousAt T'.input z :=
    (Hilbert16.OneRateLayers.PathSupply.input_continuousOn T').continuousAt
      ((T'.ordinary.domain_open.inter T'.path.domain_open).mem_nhds
        ⟨(T'.room_ordinary_range hz).1, T'.geometry.path_domain sign j hz⟩)
  have bands : Z.firstBand = K.firstBand := Fin.ext (Z.firstBand_zero.trans K.firstBand_zero.symm)
  have pulled {old : LiftedFunction Tag (n + k)} {new : LiftedFunction Tag (l + k)}
      (q : Stage.localPullback (M.complexInput k) old new) (sign : Bool) (j : Fin m)
      (f : LiftedEvaluation old (T.geometry.room sign j).domain T.input) (t : Tag) (tag : f.lift = t) :
      ∃ f' : LiftedEvaluation new (T'.geometry.room sign j).domain T'.input, f'.lift = t ∧
        ∀ z ∈ (T'.geometry.room sign j).domain, f'.jet [] z = f.jet [] z := by
    subst tag
    have sample (z : ℂ) (hz : z ∈ (T'.geometry.room sign j).domain) :
        z ∈ Seed.domain new T'.input f.lift ∧ (Seed.along new T'.input f.lift).jet [] z = f.jet [] z := by
      obtain ⟨r, jet⟩ := f.sample_representative hz
      have h := q.sample (cont sign j z hz) (t := f.lift) (input z ▸ r)
      refine ⟨h.1, h.2.trans ?_⟩
      have value : ∀ (y : ComplexSpace (n + k)) (eq : T.input z = y) (r : RepresentativeAt old f.lift (T.input z)),
          (eq ▸ r : RepresentativeAt old f.lift y).value = r.value := by
        rintro _ rfl r; rfl
      rw [value _ (input z) r]
      exact (jet []).symm
    refine ⟨{
      lift := f.lift
      jet := (Seed.along new T'.input f.lift).jet
      locally_represented := fun z hz => ?_ }, rfl, fun z hz => (sample z hz).2⟩
    obtain ⟨V, r, opened, member, tag, reads⟩ :=
      (Seed.along new T'.input f.lift).locally_represented z (sample z hz).1
    exact ⟨V, r, opened, member, tag, fun w hw => reads w ⟨hw.1, (sample w hw.2).1⟩⟩
  choose backs backLift backValue using fun sign j i =>
    pulled (p.background sign j i) sign j (e.background sign j i) _ (e.background_lift sign j i)
  choose logs logLift logValue using fun sign j i =>
    pulled (p.logarithm sign j i) sign j (e.logarithm sign j i) _ (e.logarithm_lift sign j i)
  let t := e.lift true K.firstBand
  exact ⟨{
    lift := e.lift
    root_lifts := by rw [bands]; exact e.root_lifts
    background := backs
    logarithm := logs
    background_lift := backLift
    logarithm_lift := logLift
    background_identity := fun sign j i z hz => (backValue sign j i z hz).trans (e.background_identity sign j i z hz)
    logarithm_identity := fun sign j i z hz => (logValue sign j i z hz).trans (e.logarithm_identity sign j i z hz)
    cutoffDomain := fun q => Seed.domain (Z.cutoff q) T'.input t
    cutoff := fun q => Seed.along (Z.cutoff q) T'.input t }, rfl⟩

end FramePull

/-- A bounded ordinary room which contains the image of the room of a request. -/
theorem exists_imageRoom (M : OrdinaryImage b c) (W : PacketRequest m l k c) :
    ∃ room : OrdinaryRoom n b, M.complex '' W.ordinary.larger ⊆ room.larger := by
  have bounded : Bornology.IsBounded (M.complex '' W.ordinary.larger) :=
    ((W.ordinary.larger_compact_closure.image M.complex_continuous).isBounded).subset (image_mono subset_closure)
  let center : ComplexSpace n := fun j => (b j : ℂ)
  obtain ⟨r, positive, inside⟩ := bounded.subset_ball_lt 0 center
  have half : 0 < r / 2 := half_pos positive
  refine ⟨{
    smaller := Metric.ball center (r / 2)
    larger := Metric.ball center r
    smaller_open := Metric.isOpen_ball
    larger_open := Metric.isOpen_ball
    smaller_convex := convex_ball _ _
    larger_convex := convex_ball _ _
    contains_germ := Metric.mem_ball_self half
    compact_closure := (isCompact_closedBall center (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
    larger_compact_closure := (isCompact_closedBall center r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
    closure_inside := Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))
    slack := r / 2
    slack_positive := half
    slack_ball := fun x hx y hy => ?_ }, inside⟩
  have h := Metric.closure_ball_subset_closedBall hx
  rw [Metric.mem_closedBall] at h
  rw [Metric.mem_ball] at hy ⊢
  linarith [dist_triangle y x center]

namespace OrdinaryImage

variable (M : OrdinaryImage b c)

/-- The linear part of the change of the complex independent coordinates. -/
def complexLinear (k : ℕ) : ComplexSpace (l + k) →ₗ[ℝ] ComplexSpace (n + k) where
  toFun v := Fin.append (fun a => ∑ j, (M.matrix a j : ℂ) * v (Fin.castAdd k j)) fun j => v (Fin.natAdd l j)
  map_add' v w := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [Fin.append_right, Pi.add_apply]
  map_smul' r v := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.real_smul, Complex.real_smul]
      ring
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]

/-- The linear part as a continuous linear map. -/
def complexLinearCLM (k : ℕ) : ComplexSpace (l + k) →L[ℝ] ComplexSpace (n + k) :=
  LinearMap.toContinuousLinearMap (M.complexLinear k)

theorem complexLinearCLM_apply (v : ComplexSpace (l + k)) :
    M.complexLinearCLM k v =
      Fin.append (fun a => ∑ j, (M.matrix a j : ℂ) * v (Fin.castAdd k j)) fun j => v (Fin.natAdd l j) := rfl

/-- The change of the complex independent coordinates is affine with the linear part above. -/
theorem hasFDerivAt_complexInput (x : ComplexSpace (l + k)) :
    HasFDerivAt (M.complexInput k) (M.complexLinearCLM k) x := by
  have affine : M.complexInput k = fun y => Fin.append (fun a => (M.base a : ℂ)) 0 + M.complexLinearCLM k y := by
    funext y i
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simp only [complexInput, complex, Pi.add_apply, Fin.append_left, complexLinearCLM_apply]
    · simp only [complexInput, Pi.add_apply, Fin.append_right, complexLinearCLM_apply, Pi.zero_apply, zero_add]
  rw [affine]
  exact (M.complexLinearCLM k).hasFDerivAt.const_add _

/-- The linear part is at most one plus the size of the matrix. -/
theorem norm_complexLinear_le (v : ComplexSpace (l + k)) :
    ‖M.complexLinearCLM k v‖ ≤ (1 + M.size) * ‖v‖ := by
  have s0 := M.size_nonneg
  refine norm_le_of_coordinates (by positivity) fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i
  · rw [complexLinearCLM_apply, Fin.append_left]
    calc ‖∑ j, (M.matrix a j : ℂ) * v (Fin.castAdd k j)‖
        ≤ ∑ j, |M.matrix a j| * ‖v‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (abs_nonneg _)
      _ = (∑ j, |M.matrix a j|) * ‖v‖ := by rw [Finset.sum_mul]
      _ ≤ (1 + M.size) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have : ∑ j, |M.matrix a j| ≤ M.size :=
            Finset.single_le_sum (f := fun a => ∑ j, |M.matrix a j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
          linarith
  · rw [complexLinearCLM_apply, Fin.append_right]
    calc ‖v (Fin.natAdd l j)‖ ≤ ‖v‖ := norm_le_pi_norm v _
      _ ≤ (1 + M.size) * ‖v‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)

end OrdinaryImage

/-- A function which grows at the image of a point grows, composed with the change of the complex independent
coordinates, at the point, with the constant multiplied by one plus the size of the matrix, at a nonnegative level.
Source: `04-calculus.tex:110–127,197–213,1089–1137`. -/
theorem GrowthAt.comp_complexInput (M : OrdinaryImage b c) {h : ComplexSpace (n + k) → ℂ}
    {x : ComplexSpace (l + k)} {j : Fin m} {K f : ℝ} (grow : GrowthAt F h (M.complexInput k x) j K f)
    (K0 : 0 ≤ K) (f0 : 0 ≤ f) : GrowthAt F (fun y => h (M.complexInput k y)) x j (K * (1 + M.size)) f := by
  have s0 := M.size_nonneg
  have whole : HasFDerivAt (fun y => h (M.complexInput k y))
      ((fderiv ℝ h (M.complexInput k x)).comp (M.complexLinearCLM k)) x :=
    grow.1.hasFDerivAt.comp x (M.hasFDerivAt_complexInput x)
  have value (v : ComplexSpace (l + k)) :
      fderiv ℝ (fun y => h (M.complexInput k y)) x v = fderiv ℝ h (M.complexInput k x) (M.complexLinearCLM k v) := by
    rw [whole.fderiv]
    rfl
  refine ⟨whole.differentiableAt, fun v ord late => ?_, fun v early => ?_⟩
  · rw [value]
    refine grow.2.1 _ (fun a => ?_) (fun i hi => ?_)
    · rw [OrdinaryImage.complexLinearCLM_apply, Fin.append_left]
      exact Finset.sum_eq_zero fun j _ => by rw [ord j, mul_zero]
    · rw [OrdinaryImage.complexLinearCLM_apply, Fin.append_right]
      exact late i hi
  · rw [value]
    have early' : ∀ i, F.freeNode i < j → M.complexLinearCLM k v (Fin.natAdd n i) = 0 := fun i hi => by
      rw [OrdinaryImage.complexLinearCLM_apply, Fin.append_right]
      exact early i hi
    have step := grow.2.2 _ early'
    have exp_le : Real.exp (K * f) ≤ Real.exp (K * (1 + M.size) * f) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K0 (by linarith)) f0)
    calc ‖fderiv ℝ h (M.complexInput k x) (M.complexLinearCLM k v)‖
        ≤ K * Real.exp (K * f) * ‖M.complexLinearCLM k v‖ := step
      _ ≤ K * Real.exp (K * f) * ((1 + M.size) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (M.norm_complexLinear_le v) (by positivity)
      _ ≤ K * (1 + M.size) * Real.exp (K * (1 + M.size) * f) * ‖v‖ := by
          have := mul_le_mul_of_nonneg_left exp_le (by positivity : 0 ≤ K * (1 + M.size) * ‖v‖)
          nlinarith [this]

/-- Requests which agree before the ceiling agree before it relocated to one room. -/
theorem sameBeforeCeiling_relocate {W W' : PacketRequest m l k c} (same : W.SameBeforeCeiling W')
    (room : OrdinaryRoom n b) : (PacketRequest.relocate W room).SameBeforeCeiling (PacketRequest.relocate W' room) :=
  ⟨same.labels, same.retainedJoins, same.domainUses, rfl, same.transitions, same.normalizations, same.jetOrder,
    same.taylorOrder, same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant, rfl, rfl⟩

/-- A chart which is a pullback of a chart with a served frame serves its own frame.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,1089–1137`. -/
theorem ChartFrameServed.of_pull {M : OrdinaryImage b c} {K : PacketCore Tag F n b} {Z : PacketCore Tag F l c}
    (served : ChartFrameServed K) (p : FramePull M K Z) : ChartFrameServed Z := by
  obtain ⟨mark, order, power, large, serves, firsts⟩ := served
  have bands : Z.firstBand = K.firstBand := Fin.ext (Z.firstBand_zero.trans K.firstBand_zero.symm)
  refine ⟨mark, order, power, large, fun power' low high => ?_,
    fun φ sign x hx => by rw [bands, p.lift]; exact firsts φ sign _ ((p.domain x).mp hx)⟩
  let serve := serves power' low high
  refine fun T => ⟨serve.ceiling T, serve.ceiling_positive T, fun W jet taylor below => ?_⟩
  obtain ⟨room, roomy⟩ := exists_imageRoom M W
  obtain ⟨lead, lead0, serveAt⟩ := serve.at T (PacketRequest.relocate W room) jet taylor below
  refine ⟨lead, lead0, fun W' same below' => ?_⟩
  -- the same lead on the class: the relocated requests of the class lie in the class of the relocated request
  have roomy' : M.complex '' W'.ordinary.larger ⊆ room.larger := by rw [same.ordinary]; exact roomy
  obtain ⟨near, side, jets, opened, inside, families⟩ :=
    serveAt (PacketRequest.relocate W' room) (sameBeforeCeiling_relocate same room) below'
  refine ⟨M.complex ⁻¹' near, side, jets, opened.preimage M.complex_continuous, ?_, ?_⟩
  · change M.complex (fun j => (c j : ℂ)) ∈ near
    rw [M.complex_real, M.real_germ]
    exact inside
  refine fun {_ _ _ _} A weight joins jet taylor shorter angular tuned inner less powers near' X held fit => ?_
  obtain ⟨far, common, admitted⟩ := families A weight joins jet taylor shorter angular tuned inner less powers
    (p.trials X held) (p.trials X held).box_near ((image_mono fit).trans roomy')
  refine ⟨⟨far.comparisons ++ (levelThreshold (m := m) 0 0 0).comparisons⟩,
    common.append (commonFar_levelThreshold A 0 0 0), fun κ index ready => ?_⟩
  have split (a : κ) := (RateThreshold.ready_append far _).mp (ready a).ready
  obtain ⟨S, pathS, startS⟩ := admitted κ index fun a =>
    p.trials_servedWith ((ready a).weaken fun e he => List.mem_append_left _ he)
  have width (a : κ) : (S.actual.test a).ordinary.halfWidth = X.tests.width / 2 := by rw [S.ordinary a]; rfl
  have value (a : κ) (z : ℂ) : (S.actual.test a).ordinary.value z = M.complex (X.tests.value (index a) z) := by
    rw [S.ordinary a]; rfl
  have begun (a : κ) : X.start (index a) ≤ (S.actual.test a).workingAnchor - W'.backstep :=
    (S.started a).trans (S.actual.test a).geometry_backstep.le
  obtain ⟨B, threshold, tests, taylorB⟩ := exists_swapStrip S.actual (X.tests.reindex index)
    (fun a sign j z hz => by
      have h := S.actual.ordinary_room_width a sign j z hz
      rwa [width] at h)
    (fun a z hz => fit (X.range (index a) hz))
    (fun a => (X.tests_started (index a)).trans (begun a))
    (((X.slow.reindex index).later begun).slowAbout _)
  choose rangeB startB testB using tests
  have input (a : κ) (t : ℝ) : packetRealSourcePath (B.test a) t =
      freePathInput (A.test (index a)).path (X.tests.reference (index a)) t := by
    rw [testB]
    simp only [packetRealSourcePath, freePathInput]
    change Fin.append ((X.tests.reindex index).test W'.jetOrder a |>.real_reference t)
      (fun j => (Complex.exp ((S.actual.test a).path.freeLog t j)).re) = _
    rw [S.free_log a, StripTests.test_reference]
    rfl
  have cut (a : κ) : (B.test a).workingAnchor = (S.actual.test a).workingAnchor := by rw [testB]; rfl
  have late (a : κ) {t : ℝ} (past : (B.test a).workingAnchor - W'.backstep < t) :
      freePathInput (A.test (index a)).path (X.tests.reference (index a)) t ∈ Z.realDomain := by
    rw [cut] at past
    exact X.real_room (index a) t ((begun a).trans_lt past)
  have oldInput (a : κ) (t : ℝ) : packetRealSourcePath (S.actual.test a) t =
      M.input k (freePathInput (A.test (index a)).path (X.tests.reference (index a)) t) := by
    rw [M.input_freePath]
    exact S.real_input a t
  have seeds (a : κ) : ∃ e : PacketFlagEvaluation Z (B.test a), e.lift = mark (A.test (index a)).path.freeLog := by
    rw [testB]
    obtain ⟨e, lift⟩ := p.exists_seed (rangeB a) (startB a) (fun z => by
      rw [value, StripTests.test_value]; rfl) (S.seed a)
    exact ⟨e, lift.trans (S.lifts a)⟩
  choose seed lifts using seeds
  exact ⟨{
    actual := B
    free_log := fun a => by rw [testB]; exact S.free_log a
    anchor := fun a => by rw [testB]; exact S.anchor a
    marks := fun a => by rw [testB]; exact S.marks a
    free_reference := fun a l => by rw [testB]; exact S.free_reference a l
    joins := fun a => by rw [testB]; exact S.joins a
    side_power := fun a => by rw [testB]; exact S.side_power a
    buffers := fun a => by rw [testB]; exact S.buffers a
    ordinary := fun a => by rw [testB]; rfl
    started := fun a => by rw [testB]; exact S.started a
    before := fun a => by rw [testB]; exact S.before a
    references := fun a t past => by
      have real := late a past
      refine ⟨by rw [input]; exact real, ?_⟩
      have old := (S.references a t (by rw [cut] at past; exact past)).2
      rw [input]
      have path : (B.test a).path.referenceBackground t = (S.actual.test a).path.referenceBackground t := by
        rw [testB]; rfl
      rw [path, old, oldInput]
      exact funext fun i => (p.realBackground real i).symm
    logarithm_eq := fun a r => by rw [testB]; exact S.logarithm_eq a r
    rate_eq := fun a r => by rw [testB]; exact S.rate_eq a r
    usable := fun a => by rw [testB]; exact S.usable a
    clear := fun a p over => by rw [testB]; exact S.clear a p over
    ready := fun a e mem => by
      rw [threshold] at mem
      obtain ⟨shape, seen⟩ := rateGapThreshold_shape S.actual mem
      rw [testB]
      exact S.ready a e seen
    angular := by
      obtain ⟨q, heavy, rooms⟩ := S.angular
      exact ⟨q, heavy, fun a => by rw [testB]; exact rooms a⟩
    taylor := taylorB
    seed := seed
    lifts := lifts
    real_lift := fun a sign t past => by
      have old := S.real_lift a sign t (by rw [cut] at past; exact past)
      have same : (seed a).lift = (S.seed a).lift := (lifts a).trans (S.lifts a).symm
      rw [same, input, p.lift, ← oldInput, bands]
      exact old
    growth := S.growth * (1 + M.size)
    growth_pos := mul_pos S.growth_pos (by linarith [M.size_nonneg])
    grows := fun a r => by
      have f0 : 0 ≤ (A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re :=
        (levelThreshold_ready (split a).2).2.1 _
      have inputEq : ((p.trials X held).reindex index).input a = M.complexInput k ((X.reindex index).input a) :=
        (M.complexInput_append _ _).symm
      obtain ⟨u, near_u⟩ := (p.logarithm ((X.reindex index).sign a) ((X.reindex index).band a)
        ((X.reindex index).band a)).1 r.representative ((X.reindex index).input a) r.contains
      have gi := S.grows a
      rw [inputEq] at gi
      have g := gi ⟨u.representative, u.contains, u.same_lift.trans r.same_lift⟩
      exact GrowthAt.congr_eventually near_u (g.comp_complexInput M S.growth_pos.le f0) },
    fun a => by rw [testB]; exact pathS a,
    fun step le a leads => by
      change (B.test a).geometry.commonStart = X.start (index a)
      rw [testB]
      exact startS step le a ⟨leads.1, ((RateThreshold.ready_append far _).mp leads.2.1).1,
        ((RateThreshold.ready_append far _).mp leads.2.2.1).1, leads.2.2.2.1.image M, fun t past => by
          have h := (p.domain _).mp (leads.2.2.2.2 t past)
          rwa [M.input_freePath] at h⟩⟩

#print axioms FramePull.realBackground
#print axioms FramePull.exists_seed
#print axioms GrowthAt.comp_complexInput
#print axioms sameBeforeCeiling_relocate
#print axioms ChartFrameServed.of_pull

end Hilbert16.CleanRoom

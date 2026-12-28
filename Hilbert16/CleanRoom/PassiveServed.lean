import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveChart
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushFacts
import Hilbert16.RequestRooms.AngularRooms
/-! # The served chart of a passive extension

A served chart of a core gives a served chart of its passive extension: the passive extension of the chart, with the
marks, the order and the power of the old one. Trials of the passive chart project to trials of the old chart: the
strip tests forget the added ordinary coordinates, and they are read on half their strip. The old chart serves the
projected trials at the projected request. The rooms of an old serving lie in the ordinary domains of its tests, which
are the half strips, so they are thin for the passive strip tests: every old member, with the passive strip test as
its ordinary test, its flag evaluation read through the projection and its own backgrounds and constants, is a member
of a serving of the passive chart (`FrameServing.exists_ofMembers`), once the rate and gap comparisons of the reference
family are added to the threshold. The own logarithm of a band, read through the projection, grows with the old
constant. The slow backgrounds extend in the same way.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`;
`04-calculus.tex:36–77,95–127,223–241,663–694,705–711,747–786,795–855,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### The projection forgetting the added coordinates -/

theorem norm_passiveProjection_le (y : ComplexSpace (n + q)) :
    ‖passiveOrdinaryProjection (𝕜 := ℂ) n q y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm y (Fin.castAdd q j)

theorem norm_passiveInputProjection_le (v : ComplexSpace ((n + q) + k)) :
    ‖passiveInputProjection (𝕜 := ℂ) n q k v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (passiveInputIndex n q k i)

theorem passiveInputProjection_append {𝕜 : Type} [NormedField 𝕜] (y : Fin (n + q) → 𝕜) (w : Fin k → 𝕜) :
    passiveInputProjection (𝕜 := 𝕜) n q k (Fin.append y w) =
      Fin.append (passiveOrdinaryProjection (𝕜 := 𝕜) n q y) w := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_left, Fin.append_left, passiveOrdinaryProjection]
  · simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_right, Fin.append_right]

theorem freePathInput_passive (P : FreePath F) (x : ℝ → Space (n + q)) (t : ℝ) :
    passiveInputProjection (𝕜 := ℝ) n q k (freePathInput P x t) =
      freePathInput P (fun s => passiveOrdinaryProjection (𝕜 := ℝ) n q (x s)) t :=
  passiveInputProjection_append (x t) _

/-- A function which grows at the projection of an input, read through the projection, grows at the input with the
same constant: the projection is linear, keeps the free directions and does not increase norms.
Source: `04-calculus.tex:110–127,944–963,1089–1144`. -/
theorem growthAt_passive {h : ComplexSpace (n + k) → ℂ} {x : ComplexSpace ((n + q) + k)} {j : Fin m} {K f : ℝ}
    (hK : 0 ≤ K) (g : GrowthAt F h (passiveInputProjection (𝕜 := ℂ) n q k x) j K f) :
    GrowthAt F (fun y => h (passiveInputProjection (𝕜 := ℂ) n q k y)) x j K f := by
  obtain ⟨hd, hzero, hbound⟩ := g
  let L : ComplexSpace ((n + q) + k) →L[ℝ] ComplexSpace (n + k) :=
    (passiveInputProjection (𝕜 := ℂ) n q k).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y => h (passiveInputProjection (𝕜 := ℂ) n q k y))
      ((fderiv ℝ h (passiveInputProjection (𝕜 := ℂ) n q k x)).comp L) x :=
    hd.hasFDerivAt.comp x L.hasFDerivAt
  refine ⟨hcomp.differentiableAt, fun v hv hfree => ?_, fun v hfree => ?_⟩
  · rw [hcomp.fderiv]
    change fderiv ℝ h (passiveInputProjection (𝕜 := ℂ) n q k x) (passiveInputProjection (𝕜 := ℂ) n q k v) = 0
    refine hzero _ (fun a => ?_) (fun l hl => ?_)
    · rw [passiveInputProjection_ordinary]
      exact hv _
    · rw [passiveInputProjection_free]
      exact hfree l hl
  · rw [hcomp.fderiv]
    change ‖fderiv ℝ h (passiveInputProjection (𝕜 := ℂ) n q k x) (passiveInputProjection (𝕜 := ℂ) n q k v)‖ ≤ _
    refine (hbound _ fun l hl => ?_).trans ?_
    · rw [passiveInputProjection_free]
      exact hfree l hl
    · exact mul_le_mul_of_nonneg_left (norm_passiveInputProjection_le v) (mul_nonneg hK (Real.exp_pos _).le)

/-! ### Strip tests on half their strip -/

theorem interpolationStrip_half {w : ℝ} (hw : 0 < w) : interpolationStrip (w / 2) ⊆ interpolationStrip w := by
  intro z hz
  change |z.im| < w / 2 at hz
  change |z.im| < w
  linarith [half_lt_self hw]

/-- An ordinary test read on a strip inside its domain. -/
def _root_.Hilbert16.Blueprint.OrdinaryTest.onStrip {d N : ℕ} {c : Space d} (T : OrdinaryTest d c N) (w : ℝ)
    (hw : 0 < w) (sub : interpolationStrip w ⊆ T.domain) : OrdinaryTest d c N where
  domain := interpolationStrip w
  domain_open := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  value := T.value
  holomorphic := T.holomorphic.mono sub
  real_symmetric z hz hzs := T.real_symmetric z (sub hz) (sub hzs)
  start := T.start
  halfWidth := w
  halfWidth_positive := hw
  forward_domain _ _ hz := hz
  real_reference := T.real_reference
  real_agreement u hu := T.real_agreement u (sub hu)
  return_to_germ := T.return_to_germ
  slow_jets := T.slow_jets

/-- Strip tests of the passive chart projected to the old coordinates and read on half their strip. -/
def _root_.Hilbert16.CleanRoom.StripTests.passiveHalf {ι : Type} (O : StripTests (n + q) (Fin.append b r) ι) :
    StripTests n b ι where
  width := O.width / 2
  width_positive := half_pos O.width_positive
  value i z := passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value i z)
  reference i s := passiveOrdinaryProjection (𝕜 := ℝ) n q (O.reference i s)
  start := O.start
  test N i := (passivePushOrdinary (k := 0) (O.test N i)).onStrip (O.width / 2) (half_pos O.width_positive)
    (by
      change interpolationStrip (O.width / 2) ⊆ (O.test N i).domain
      rw [O.test_domain N i]
      exact interpolationStrip_half O.width_positive)
  test_value N i := by
    change (fun z => passiveOrdinaryProjection (𝕜 := ℂ) n q ((O.test N i).value z)) = _
    rw [O.test_value N i]
  test_reference N i := by
    change (fun u => passiveOrdinaryProjection (𝕜 := ℝ) n q ((O.test N i).real_reference u)) = _
    rw [O.test_reference N i]
  test_start N i := O.test_start N i
  test_domain _ _ := rfl
  test_width _ _ := rfl
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound i z hz := (norm_passiveProjection_le _).trans
    (O.value_bound i z (interpolationStrip_half O.width_positive hz))
  slope_bound i z hz := by
    have hz' := interpolationStrip_half O.width_positive hz
    have hdom : z ∈ (O.test 0 i).domain := by
      rw [O.test_domain 0 i]
      exact hz'
    have hd : DifferentiableAt ℂ (O.value i) z := by
      rw [← O.test_value 0 i]
      exact ((O.test 0 i).holomorphic z hdom).differentiableAt
    have hcomp : HasDerivAt (passiveOrdinaryProjection (𝕜 := ℂ) n q ∘ O.value i)
        (passiveOrdinaryProjection (𝕜 := ℂ) n q (deriv (O.value i) z)) z :=
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt
    change ‖deriv (passiveOrdinaryProjection (𝕜 := ℂ) n q ∘ O.value i) z‖ ≤ O.bound
    rw [hcomp.deriv]
    exact (norm_passiveProjection_le _).trans (O.slope_bound i z hz')
  jetBound := O.jetBound
  jet_bound i j a u := O.jet_bound i (Fin.castAdd q j) a u

theorem _root_.Hilbert16.CleanRoom.StripTests.SlowAfter.passiveHalf {ι : Type}
    {O : StripTests (n + q) (Fin.append b r) ι} {start : ι → ℝ} (h : O.SlowAfter start) :
    O.passiveHalf.SlowAfter start := by
  intro a positive
  obtain ⟨small, bound⟩ := h a positive
  exact ⟨small, fun i j u hu => bound i (Fin.castAdd q j) u hu⟩

/-! ### Trials projected to the old chart -/

section Trials

variable {K : PacketCore Tag F n b} {near : Set (ComplexSpace (n + q))} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

/-- Trials of the passive chart projected to trials of the old chart, on half their strip. -/
def _root_.Hilbert16.CleanRoom.FrameTrials.passiveHalf (X : FrameTrials (passiveChart K q r) near order A) :
    FrameTrials K (passiveOrdinaryProjection (𝕜 := ℂ) n q '' near) order A where
  tests := X.tests.passiveHalf
  box := passiveOrdinaryProjection (𝕜 := ℂ) n q '' X.box
  box_compact := X.box_compact.image (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  box_near := image_mono X.box_near
  range i := fun _ hz => mem_image_of_mem _ (X.range i (interpolationStrip_half X.tests.width_positive hz))
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow.passiveHalf
  real_room i t ht := by
    have h := X.real_room i t ht
    change passiveInputProjection (𝕜 := ℝ) n q k (freePathInput (A.test i).path (X.tests.reference i) t) ∈
      K.realDomain at h
    rw [freePathInput_passive] at h
    exact h
  background_jets i l a ha := by
    have h := X.background_jets i l a ha
    have e : ∀ t, passiveInputProjection (𝕜 := ℝ) n q k (freePathInput (A.test i).path (X.tests.reference i) t) =
        freePathInput (A.test i).path (X.tests.passiveHalf.reference i) t :=
      fun t => freePathInput_passive _ _ t
    change realJet a (fun t => (K.realBackgroundFunction (passiveInputProjection (𝕜 := ℝ) n q k
      (freePathInput (A.test i).path (X.tests.reference i) t)) l : ℂ)) (X.point i).re = _ at h
    simp only [e] at h
    exact h

theorem _root_.Hilbert16.CleanRoom.FrameTrials.passiveHalf_input (X : FrameTrials (passiveChart K q r) near order A)
    (i : ι) : passiveInputProjection (𝕜 := ℂ) n q k (X.input i) = X.passiveHalf.input i := by
  change passiveInputProjection (𝕜 := ℂ) n q k
    (Fin.append (X.tests.value i (X.point i)) fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)) = _
  exact passiveInputProjection_append _ _

theorem ready_append_left {P : FreePath F} {u : ℝ} {H₁ H₂ : RateThreshold m}
    (h : RateThreshold.Ready ⟨H₁.comparisons ++ H₂.comparisons⟩ P u) : H₁.Ready P u :=
  fun e he => h e (List.mem_append_left _ he)

theorem ready_append_right {P : FreePath F} {u : ℝ} {H₁ H₂ : RateThreshold m}
    (h : RateThreshold.Ready ⟨H₁.comparisons ++ H₂.comparisons⟩ P u) : H₂.Ready P u :=
  fun e he => h e (List.mem_append_right _ he)

variable {X : FrameTrials (passiveChart K q r) near order A}

/-- A passive trial which leads its start at the threshold with the rate and gap comparisons of the reference family
added leads it at the threshold, projected. -/
theorem leadsBy_passiveHalf {far : RateThreshold m} {step : ℝ} {i : ι}
    (h : X.LeadsBy ⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩ step i) :
    X.passiveHalf.LeadsBy far step i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ready_append_left h2, ready_append_left h3, h4.passiveHalf, fun t ht => ?_⟩
  have h := h5 t ht
  change passiveInputProjection (𝕜 := ℝ) n q k (freePathInput (A.test i).path (X.tests.reference i) t) ∈
    K.realDomain at h
  rw [freePathInput_passive] at h
  exact h

theorem servedWith_passiveHalf {far : RateThreshold m} {lead : ℝ} {i : ι}
    (h : X.ServedWith ⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩ lead i) :
    X.passiveHalf.ServedWith far lead i := by
  obtain ⟨ready, early | ⟨step, longer, leads⟩⟩ := h
  · exact ⟨ready_append_left ready, Or.inl ⟨early.1, ready_append_left early.2.1, early.2.2⟩⟩
  · exact ⟨ready_append_left ready, Or.inr ⟨step, longer, leadsBy_passiveHalf leads⟩⟩

end Trials

/-! ### Members of a serving of the passive chart -/

section MemberTests

variable {K : PacketCore Tag F n b} {W : PacketRequest m (n + q) k (Fin.append b r)}

/-- A test of the projected request with an ordinary test of the passive chart over its own: its path, anchor and
geometry, with the passive ordinary test. -/
def passiveMemberTest (U : PacketTest F n b (projectRequest r W)) (T : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder)
    (range : ∀ sign j z, z ∈ (U.geometry.room sign j).domain → z ∈ T.domain ∧ T.value z ∈ W.ordinary.larger)
    (start : T.start ≤ U.workingAnchor - W.backstep) : PacketTest F (n + q) (Fin.append b r) W where
  path := U.path
  ordinary := T
  workingAnchor := U.workingAnchor
  working_anchor_after_tuning := U.working_anchor_after_tuning
  geometry := U.geometry
  geometry_order := U.geometry_order
  side_weight_guard := U.side_weight_guard
  join_epsilon_guard := U.join_epsilon_guard
  full_ordinary_range sign j z hz _ := range sign j z hz
  backstep_room := start
  path_backstep := U.path_backstep
  geometry_backstep := U.geometry_backstep

variable {U : PacketTest F n b (projectRequest r W)} {T : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder}
  {range : ∀ sign j z, z ∈ (U.geometry.room sign j).domain → z ∈ T.domain ∧ T.value z ∈ W.ordinary.larger}
  {start : T.start ≤ U.workingAnchor - W.backstep}

theorem passiveMemberTest_input (value : ∀ z, passiveOrdinaryProjection (𝕜 := ℂ) n q (T.value z) = U.ordinary.value z)
    (z : ℂ) :
    passiveInputProjection (𝕜 := ℂ) n q k ((passiveMemberTest U T range start).input z) = U.input z := by
  change passiveInputProjection (𝕜 := ℂ) n q k (Fin.append (T.value z) fun j => Complex.exp (U.path.freeLog z j)) =
    Fin.append (U.ordinary.value z) fun j => Complex.exp (U.path.freeLog z j)
  rw [passiveInputProjection_append, value z]

theorem passiveMemberTest_source
    (reference : ∀ u, passiveOrdinaryProjection (𝕜 := ℝ) n q (T.real_reference u) = U.ordinary.real_reference u)
    (t : ℝ) :
    passiveInputProjection (𝕜 := ℝ) n q k (packetRealSourcePath (passiveMemberTest U T range start) t) =
      packetRealSourcePath U t := by
  change passiveInputProjection (𝕜 := ℝ) n q k
      (Fin.append (T.real_reference t) fun j => (Complex.exp (U.path.freeLog t j)).re) =
    Fin.append (U.ordinary.real_reference t) fun j => (Complex.exp (U.path.freeLog t j)).re
  rw [passiveInputProjection_append, reference t]

/-- The flag evaluation of the old chart along the old test, read through the projection along the passive test. -/
def passiveFlagEvaluation (value : ∀ z, passiveOrdinaryProjection (𝕜 := ℂ) n q (T.value z) = U.ordinary.value z)
    (E : PacketFlagEvaluation K U) : PacketFlagEvaluation (passiveChart K q r) (passiveMemberTest U T range start) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := passiveLiftLifted (passiveMemberTest_input value) (E.background sign j l)
  logarithm sign j l := passiveLiftLifted (passiveMemberTest_input value) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity sign j l z hz :=
    ((passivePushFacts n q k).2.2.2.2.2.1 _ z).trans (E.background_identity sign j l z hz)
  logarithm_identity sign j l z hz :=
    ((passivePushFacts n q k).2.2.2.2.2.1 _ z).trans (E.logarithm_identity sign j l z hz)
  cutoffDomain := E.cutoffDomain
  cutoff c := passiveLiftLifted (passiveMemberTest_input value) (E.cutoff c)

end MemberTests

section Members

variable {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {W : PacketRequest m (n + q) k (Fin.append b r)} {near : Set (ComplexSpace (n + q))} {order n₁ : ℕ}
  {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
  {X : FrameTrials (passiveChart K q r) near order A} {index : κ → ι}

/-- The rooms of an old serving of the projected trials lie in the half strips. -/
theorem passive_room_half (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index)) (a : κ)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((S.actual.test a).geometry.room sign j).domain) :
    z ∈ interpolationStrip (X.tests.width / 2) := by
  have h := ((S.actual.test a).full_ordinary_range sign j z hz ((S.actual.test a).cut_lt_re_of_mem_room hz).le).1
  rw [S.ordinary a] at h
  exact h

theorem passive_room_range (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index))
    (hlarger : X.box ⊆ W.ordinary.larger) (a : κ) :
    ∀ sign j z, z ∈ ((S.actual.test a).geometry.room sign j).domain →
      z ∈ (X.tests.test W.jetOrder (index a)).domain ∧
        (X.tests.test W.jetOrder (index a)).value z ∈ W.ordinary.larger := by
  intro sign j z hz
  have hz' : z ∈ interpolationStrip X.tests.width :=
    interpolationStrip_half X.tests.width_positive (passive_room_half S a hz)
  refine ⟨?_, ?_⟩
  · rw [X.tests.test_domain]
    exact hz'
  · rw [X.tests.test_value]
    exact hlarger (X.range (index a) hz')

theorem passive_room_start (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index))
    (a : κ) : (X.tests.test W.jetOrder (index a)).start ≤ (S.actual.test a).workingAnchor - W.backstep := by
  rw [X.tests.test_start]
  exact (X.tests_started (index a)).trans ((S.started a).trans_eq (S.actual.test a).geometry_backstep)

theorem passive_room_value (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index))
    (a : κ) (z : ℂ) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q ((X.tests.test W.jetOrder (index a)).value z) =
      (S.actual.test a).ordinary.value z :=
  (congrArg (fun T => OrdinaryTest.value T z) (S.ordinary a)).symm

theorem passive_room_reference (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index))
    (a : κ) (u : ℝ) :
    passiveOrdinaryProjection (𝕜 := ℝ) n q ((X.tests.test W.jetOrder (index a)).real_reference u) =
      (S.actual.test a).ordinary.real_reference u :=
  (congrArg (fun T => OrdinaryTest.real_reference T u) (S.ordinary a)).symm

/-- A member of a serving of the passive chart at a selected trial, from the member of an old serving of the projected
trials: its path, geometry, backgrounds and constants, with the passive strip test. -/
def passiveMember (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index))
    (hlarger : X.box ⊆ W.ordinary.larger) {p : AngularParameters m} (hp : ∀ a, (S.actual.test a).InAngularRoomsAt p)
    (a : κ) :
    FrameMember (passiveChart K q r) mark power W X (index a) p.side S.actual.commonBound S.actual.commonBound
      S.actual.polylogBound S.actual.geometry_error where
  test := passiveMemberTest (S.actual.test a) (X.tests.test W.jetOrder (index a)) (passive_room_range S hlarger a)
    (passive_room_start S a)
  evaluation := passiveFlagEvaluation (passive_room_value S a) (S.seed a)
  background := S.actual.backgroundControl a
  ordinary := rfl
  free_log := S.free_log a
  anchor := S.anchor a
  rules := S.actual.free_rules a
  marks := S.marks a
  real := S.free_reference a
  started := S.started a
  before := S.before a
  values l := ⟨S.logarithm_eq a l, S.rate_eq a l⟩
  usable := S.usable a
  clear := S.clear a
  constant_le := S.actual.geometry_bound a
  power_le := S.actual.polylog_bound a
  buffer_le := S.buffers a
  error_le := S.actual.geometry_error_bound a
  side_power := S.side_power a
  epsilon_eq := S.joins a
  angular := ⟨fun j => congrFun (S.joins a) j, (hp a).2.1, (hp a).2.2.1, (hp a).2.2.2.1, (hp a).2.2.2.2⟩
  thin _ _ _ hz := passive_room_half S a hz
  controls sign j l := ⟨S.actual.background_bound a sign j l, S.actual.background_reference a sign j l,
    fun z hz => ⟨S.actual.background_domain a sign j l ⟨hz, ((S.actual.test a).cut_lt_re_of_mem_room hz).le⟩,
      S.actual.background_value a sign j l hz⟩⟩
  references t ht := by
    have hs := passiveMemberTest_source (range := passive_room_range S hlarger a) (start := passive_room_start S a)
      (passive_room_reference S a) t
    obtain ⟨h1, h2⟩ := S.references a t ht
    refine ⟨?_, ?_⟩
    · show passiveInputProjection (𝕜 := ℝ) n q k _ ∈ K.realDomain
      rw [hs]
      exact h1
    · show _ = K.realBackgroundFunction (passiveInputProjection (𝕜 := ℝ) n q k _)
      rw [hs]
      exact h2
  lift := S.lifts a
  real_lift sign t ht := by
    have hs := passiveMemberTest_source (range := passive_room_range S hlarger a) (start := passive_room_start S a)
      (passive_room_reference S a) t
    show _ = K.realLift (passiveInputProjection (𝕜 := ℝ) n q k _)
    rw [hs]
    exact S.real_lift a sign t ht

/-- The own logarithm of the band of a passive trial grows at its input with the constant of the old serving. -/
theorem passive_grows (S : FrameServing K mark power (projectRequest r W) (X.passiveHalf.reindex index)) (a : κ)
    (ρ : RepresentativeAt ((passiveChart K q r).logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
      (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))) :
    GrowthAt F (((passiveChart K q r).logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value
      ρ.representative) (X.input (index a)) (X.band (index a)) S.growth
      ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re) := by
  have e : (X.passiveHalf.reindex index).input a = passiveInputProjection (𝕜 := ℂ) n q k (X.input (index a)) :=
    (X.passiveHalf_input (index a)).symm
  have g : GrowthAt F ((K.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value ρ.representative)
      ((X.passiveHalf.reindex index).input a) (X.band (index a)) S.growth
      ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re) :=
    S.grows a ⟨ρ.representative, by rw [e]; exact ρ.contains, ρ.same_lift⟩
  rw [e] at g
  exact growthAt_passive S.growth_pos.le g

end Members

/-! ### The service of the frame on the passive chart -/

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem servesTrialsAt_passive {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {jets : ℕ}
    {W : PacketRequest m (n + q) k (Fin.append b r)} {side lead : ℝ}
    (h : ServesTrialsAt K mark order power near jets (projectRequest r W) side lead) :
    ServesTrialsAt (passiveChart K q r) mark order power (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) jets W
      side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hback hrooms hexplicit inner hinner hpower near' X hnear hlarger
  obtain ⟨far, hfar, hserve⟩ := h A hside hjoin hjet htaylor hback hrooms hexplicit inner hinner hpower X.passiveHalf
    (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy) (by rintro _ ⟨y, hy, rfl⟩; exact mem_image_of_mem _ (hlarger hy))
  refine ⟨⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩, fun e he => ?_, fun κ index hserved => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hfar e he
    · exact (rateGapThreshold_shape A he).1
  obtain ⟨S, hstart, hlead⟩ := hserve κ index (fun a => servedWith_passiveHalf (far := far) (hserved a))
  obtain ⟨p, hside', hp⟩ := S.angular
  obtain ⟨Sv, hSv⟩ := FrameServing.exists_ofMembers X index hside' S.actual.commonBound_positive
    (passiveMember S hlarger hp) (fun a => ready_append_right (hserved a).1) S.growth S.growth_pos
    (fun a ρ => passive_grows S a ρ)
  refine ⟨Sv, fun a => ?_, fun step hs a hl => ?_⟩
  · rw [hSv a]
    exact hstart a
  · rw [hSv a]
    exact hlead step hs a (leadsBy_passiveHalf (far := far) hl)

theorem projectRequest_withBackstep (W : PacketRequest m (n + q) k (Fin.append b r)) (back : ℝ)
    (longer : W.backstep ≤ back) :
    projectRequest r (W.withBackstep back longer) = (projectRequest r W).withBackstep back longer := rfl

theorem complexify_passive_mem {near : Set (ComplexSpace n)} (h : Hilbert16.Blueprint.complexify b ∈ near) :
    Hilbert16.Blueprint.complexify (Fin.append b r) ∈ passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near := by
  change passiveOrdinaryProjection (𝕜 := ℂ) n q (fun j => ((Fin.append b r) j : ℂ)) ∈ near
  rw [passiveOrdinaryProjection_append_cast]
  exact h

theorem sameBeforeCeiling_project {R R' : PacketRequest m (n + q) k (Fin.append b r)} (h : R.SameBeforeCeiling R') :
    (projectRequest r R).SameBeforeCeiling (projectRequest r R') where
  labels := h.labels
  retainedJoins := h.retainedJoins
  domainUses := h.domainUses
  derivatives := by
    show passivePushWords R'.derivatives = passivePushWords R.derivatives
    rw [h.derivatives]
  transitions := h.transitions
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant
  ordinary := by
    show passiveProjectedRoom r R'.ordinary = passiveProjectedRoom r R.ordinary
    rw [h.ordinary]
  ordinaryDomainRequirements := by
    show R'.ordinaryDomainRequirements.map _ = R.ordinaryDomainRequirements.map _
    rw [h.ordinaryDomainRequirements]

theorem servesFrameAt_passive {K : PacketCore Tag F n b} {W : PacketRequest m (n + q) k (Fin.append b r)}
    (h : ServesFrameAt K mark order power (projectRequest r W)) :
    ServesFrameAt (passiveChart K q r) mark order power W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨near, side, jets, hopen, hb, hs⟩ := hall (projectRequest r W') (sameBeforeCeiling_project same) below
  exact ⟨passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near, side, jets,
    hopen.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous, complexify_passive_mem hb,
    servesTrialsAt_passive (W := W') hs⟩

theorem servesFrame_passive {K : PacketCore Tag F n b} (h : ServesFrame K mark order power) :
    ServesFrame (passiveChart K q r) mark order power := by
  intro T
  obtain ⟨ceiling, positive, all⟩ := h T
  exact ⟨ceiling, positive, fun W jet taylor below =>
    servesFrameAt_passive (all (projectRequest r W) jet taylor below)⟩

theorem firstMarks_passive {K : PacketCore Tag F n b} (h : FirstMarks K mark) :
    FirstMarks (passiveChart K q r) mark :=
  fun φ sign x hx => h φ sign (passiveInputProjection (𝕜 := ℝ) n q k x) hx

theorem chartFrameServed_passive {K : PacketCore Tag F n b} (h : ChartFrameServed K) :
    ChartFrameServed (passiveChart K q r) := by
  obtain ⟨mark, order, power, room, serves, first⟩ := h
  exact ⟨mark, order, power, room, (fun p low high => servesFrame_passive (serves p low high)), firstMarks_passive first⟩

/-! ### Slow backgrounds and the served chart -/

theorem complexify_passiveProjection (x : Space (n + q)) :
    Hilbert16.Blueprint.complexify (passiveOrdinaryProjection (𝕜 := ℝ) n q x) =
      passiveOrdinaryProjection (𝕜 := ℂ) n q (Hilbert16.Blueprint.complexify x) := by
  funext j
  rfl

theorem realNeighbourhood_passive {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)}
    (h : RealNeighbourhood K near) :
    RealNeighbourhood (passiveChart K q r) (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) where
  opened := h.opened.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  contains := complexify_passive_mem h.contains
  real x hx := by
    have hx' : Hilbert16.Blueprint.complexify (passiveOrdinaryProjection (𝕜 := ℝ) n q x) ∈ near := by
      rw [complexify_passiveProjection]
      exact hx
    exact h.real _ hx'

theorem slowBackgrounds_passive {K : PacketCore Tag F n b} (h : SlowBackgrounds K) :
    SlowBackgrounds (passiveChart K q r) := by
  intro J
  obtain ⟨near, jets, hnear, hall⟩ := h J
  refine ⟨passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near, jets, realNeighbourhood_passive hnear, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
  obtain ⟨M, H, hM, hfar, hbound⟩ := hall A hj ht htuned O.passiveHalf (passiveOrdinaryProjection (𝕜 := ℂ) n q '' box)
    (hbox.image (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (fun i z hz => mem_image_of_mem _ (hrange i (interpolationStrip_half O.width_positive hz))) hslow.passiveHalf
  refine ⟨M, H, hM, hfar, fun i lower t hlt hcut hstart hray hready l a ha => ?_⟩
  have hb := hbound i lower t hlt hcut hstart hray hready l a ha
  have e : (fun s : ℝ => K.realBackgroundFunction (freePathInput (A.test i).path (O.passiveHalf.reference i) s) l) =
      fun s => (passiveChart K q r).realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    funext s
    exact congrArg (fun x => K.realBackgroundFunction x l) (freePathInput_passive _ _ s).symm
  rw [e] at hb
  exact hb

/-- The served chart of the passive extension: the passive extension of the chart, with the marks, the order and the
power of the old one. Source: `04-calculus.tex:36–77,95–127,223–241,663–694,1089–1144`. -/
def passiveServedChart {K : PacketCore Tag F n b} (V : ServedChart K) : ServedChart (passiveChart K q r) where
  chart := passiveChart V.chart q r
  background := congrArg (fun g sign j l => passivePull n q k (g sign j l)) V.background
  logarithm := congrArg (fun g sign j l => passivePull n q k (g sign j l)) V.logarithm
  lift x hx := V.lift (passiveInputProjection (𝕜 := ℝ) n q k x) hx
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := slowBackgrounds_passive V.slow
  served := chartFrameServed_passive V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power p low high := servesFrame_passive (V.serves_at_power p low high)
  first_mark := firstMarks_passive V.first_mark

theorem passiveServedChart_chart {K : PacketCore Tag F n b} (V : ServedChart K) :
    (passiveServedChart (q := q) (r := r) V).chart = passiveChart V.chart q r := rfl

#print axioms growthAt_passive
#print axioms passiveMember
#print axioms passive_grows
#print axioms servesTrialsAt_passive
#print axioms servesFrame_passive
#print axioms slowBackgrounds_passive
#print axioms passiveServedChart

end Hilbert16.CleanRoom.PassiveLaw

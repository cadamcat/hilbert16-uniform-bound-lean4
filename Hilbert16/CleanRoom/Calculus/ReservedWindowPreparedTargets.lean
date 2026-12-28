import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.GaussianStrips
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedAims
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.RequestRooms.AngularRooms
/-! # Profiled anchor families at the prepared working cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OrdinaryPacketPackages

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4500000 in
/-- The selected scalar profile and every derivative control survive
the later literal cut. The ordinary values still have the same offset.
Source: `04-calculus.tex:42–77,717–729,743–784`. -/
theorem AimedTests.anchorProfile_onWindowReading
    (P : WindowReading C) (a : P.Answer)
    {x : ℕ → Space n} {p : ℕ → Space k}
    (X : AimedTests V near (P.admission a) x p (fun _ => 0))
    {T : PacketTargets C (P.working a)} {names : List (RateExpression m)}
    (I : IndependentAnchorTests T names) (family : I.family = P.reading a X.family)
    (points : ∀ q i, T.point (I.subsequence q) (Fin.castAdd k i) = x q i) :
    Nonempty (OrdinaryAnchorProfileData I) := by
  let R := P.working a
  let fit := refines_replyReference R (P.reserve_nonnegative a)
  have test (q : ℕ) : I.family.test q = (X.family.test q).weaken fit := by rw [family]; rfl
  obtain ⟨H⟩ := X.gaussian.controls R.jetOrder (max R.jetOrder R.taylorOrder)
  have low {q : ℕ} {sign : Bool} {j : Fin m} {z : ℂ}
      (here : z ∈ ((I.family.test q).geometry.room sign j).domain) : |z.im| < 1 :=
    X.thin ((X.family.test q).weaken_domain_subset fit (test q ▸ here))
  have inside (q : ℕ) (sign : Bool) (j : Fin m) :
      ((I.family.test q).geometry.room sign j).domain ⊆ (X.profile R.jetOrder q).domain := fun z here => by
    rw [X.gaussian.domain]
    exact low here
  refine ⟨{
    scalar := X.profile R.jetOrder
    domain := inside
    start := fun q => ?_
    anchor := fun q => ?_
    range := fun q sign j z here => X.gaussian.bounded _ q (low here)
    values := fun q z i => ?_
    control := taylorData_of_scalars H _ _ _ inside
    scalar_taylor := fun M => X.gaussian.taylor _ _ (fun q sign j z here => low here) M
    scalar_deriv := ⟨_, fun q sign j z here _ => X.profile_bound _ q (low here)⟩
    scalar_complex_jets := ⟨((R.jetOrder + 1).factorial : ℝ) * 3, by positivity, fun a order q sign j z here _ => ?_⟩ }⟩
  · rw [test q]
    exact (X.profile_start _ q).trans
      (sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) (X.family.test q).workingAnchor)
  · rw [test q]
    change (X.profile R.jetOrder q).value ((X.family.test q).workingAnchor : ℂ) 0 = 1
    have h := X.profile_time R.jetOrder q
    rwa [AimedTests.time, add_zero, ← X.working q] at h
  · rw [test q]
    change (X.family.test q).ordinary.value z i = _
    rw [X.value, points q i]
    exact X.gaussian.values _ q z i
  · have h := X.gaussian.jets R.jetOrder a q 0 (low here)
    rw [iteratedDeriv_eq_iterate] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le order) (by norm_num))

set_option maxHeartbeats 5000000 in
/-- Through each constrained target sequence, construct the tests
at the earlier admission and keep them beside the exact profiled
family on its literal working request.
Source: `02-flags.tex:288–407`; `03-separation.tex:91–112,1335–1392`;
`04-calculus.tex:42–77,704–794`. -/
theorem WindowReading.exists_profiledWindowTargets_withReference
    (P : WindowReading C)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (H : PacketAvailability C (fun R => (P.cuts (first R)).plan (paid R)))
    (record : P.Aims V near growth H)
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (P.working (first R)))
    (ins : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T [],
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤ 2 * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      (∃ B : ControlledPacketTests F b (P.admission (first R)) ℕ,
        I.family = P.reading (first R) B ∧ B.InAngularRooms ∧ V.carrier.Carries B) ∧
      ∃ history : ℕ → H.History, ∀ q,
        (H.state (history q)).request = P.working (first R) ∧
        HEq ((H.state (history q)).family.test ()) (I.family.test q) ∧
        ((H.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (H.state (history q)).family (H.state (history q)).evaluation L (growth L) := by
  let a := first R
  let admissionTargets : PacketTargets C (P.admission a) := { T with }
  obtain ⟨σ, strict, ⟨X⟩⟩ := exists_testsAtTargets (R := P.admission a) service regime (within R) (below a) admissionTargets
  obtain ⟨S, family, exactS, held, grows, lifts, far, names, cover⟩ :=
    record a X
  have clockFree : S.family.threshold.ClockFree := by rw [family]; exact X.clock_free
  have input (q : ℕ) : (S.family.test q).input (S.family.test q).workingAnchor = fun j => (T.point (σ q) j : ℂ) := by
    rw [family]
    change (X.family.test q).input (X.family.test q).workingAnchor = _
    have value := X.input (fun q l => T.flag.positive _ _) q
    have time : X.time q = (X.family.test q).workingAnchor := by rw [X.working q]; exact add_zero _
    rw [time] at value
    rw [value, T.point_eq]
  let I : IndependentAnchorTests T [] := {
    subsequence := σ
    strictMono := strict
    family := S.family
    evaluation := S.evaluation
    comparisons := fun _ h => (List.not_mem_nil h).elim
    coverage := ⟨far, names, cover⟩
    anchor_input := input
    anchor_room := fun q sign => (S.family.test q).root_ray_of_anchor_le _ T.firstBand_zero sign le_rfl
    anchor_lift := fun q sign => by rw [lifts q]; exact X.target_lift q sign _ T.firstBand_zero
    anchors_far := by rw [family]; exact X.anchors_far
    threshold_clockFree := clockFree }
  have profile : Nonempty (OrdinaryAnchorProfileData I) :=
    AimedTests.anchorProfile_onWindowReading P a X I family (fun _ _ => rfl)
  have plane (q : ℕ) (z : ℂ) : OrdinaryConstraint b M ((I.family.test q).ordinary.value z) := by
    change OrdinaryConstraint b M ((S.family.test q).ordinary.value z)
    rw [family]
    change OrdinaryConstraint b M ((X.family.test q).ordinary.value z)
    rw [X.value]
    exact X.plane d M q (ins (σ q)) z
  have geometry : Nonempty (UniformAnchorGeometry I) :=
    ⟨{ S.controls with }⟩
  have forward : I.family.UniformForwardThresholds := by
    intro G listed
    refine S.forward G (fun e he => ?_) listed
    obtain ⟨t, ht, eq⟩ := listed e he
    rw [eq]
    exact clockFree t ht
  have growthAt := grows R (paid R).refines
  have carried : V.carrier.Carries X.family := V.carrier_carries.mpr
    ⟨X.tracked.rulesTo, fun i => (X.side_power i).le, X.tracked.references, X.taylor⟩
  exact ⟨I, profile, plane, ⟨S.bounds⟩, geometry, forward, S.rate, fun L ext => (growthAt L ext).1,
    ⟨X.family, family, X.angular, carried⟩,
    S.history, fun q => ⟨S.request q, S.tests q, S.lifts q, fun L ext => (growthAt L ext).2 q⟩⟩

#print axioms WindowReading.exists_profiledWindowTargets_withReference

theorem PreparedScalarAnswers.exists_profiledWindowTargets_withReference
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (P.working (first R)))
    (ins : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ I : IndependentAnchorTests T [],
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤ 2 * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      (∃ B : ControlledPacketTests F b (P.admission (first R)) ℕ,
        I.family = P.reading (first R) B ∧ B.InAngularRooms ∧ V.carrier.Carries B) ∧
      ∃ history : ℕ → H.availability.History, ∀ q,
        (H.availability.state (history q)).request = P.working (first R) ∧
        HEq ((H.availability.state (history q)).family.test ()) (I.family.test q) ∧
        ((H.availability.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (H.availability.state (history q)).family (H.availability.state (history q)).evaluation L (growth L) :=
  WindowReading.exists_profiledWindowTargets_withReference P.windowReading first paid _
    (P.windowReading_aims first paid joins service regime within below)
    joins service regime within below d M R T ins

set_option maxHeartbeats 5000000 in
/-- The selected profiled family on its literal working request. -/
theorem PreparedScalarAnswers.exists_profiledWindowTargets
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (d : ℕ) (M : Fin d → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (P.working (first R)))
    (ins : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ I : IndependentAnchorTests T [],
      Nonempty (OrdinaryAnchorProfileData I) ∧ (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧ Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q j u, (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog j u ≤ 2 * (I.family.test q).path.rate j u) ∧
      (∀ L, L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growth L)) ∧
      ∃ history : ℕ → H.availability.History, ∀ q,
        (H.availability.state (history q)).request = P.working (first R) ∧
        HEq ((H.availability.state (history q)).family.test ()) (I.family.test q) ∧
        ((H.availability.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L, L.GrowthExtension R →
          PacketLabelGrowth (H.availability.state (history q)).family (H.availability.state (history q)).evaluation L (growth L) := by
  obtain ⟨I, profile, plane, bounds, geometry, forward, rate, growth, _, histories⟩ :=
    P.exists_profiledWindowTargets_withReference first paid joins service regime within below d M R T ins
  exact ⟨I, profile, plane, bounds, geometry, forward, rate, growth, histories⟩

#print axioms AimedTests.anchorProfile_onWindowReading
#print axioms PreparedScalarAnswers.exists_profiledWindowTargets_withReference
#print axioms PreparedScalarAnswers.exists_profiledWindowTargets

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

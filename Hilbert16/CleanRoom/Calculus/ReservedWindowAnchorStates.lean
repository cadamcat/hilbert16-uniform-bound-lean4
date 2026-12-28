import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RequestRooms.AngularRooms
/-! # The initial states of a prepared scalar answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

private theorem PreparedScalarAnswers.anchorFamily_of_admittedTests
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (targets : PacketTargets C (P.working a)) {index : ℕ → ℕ} (strict : StrictMono index)
    (X : AimedTests V near (P.admission a) (fun q j => targets.point (index q) (Fin.castAdd k j))
      (fun q l => targets.flag.scale (index q) (F.freeNode l)) (fun _ => 0)) :
    ∃ (I : IndependentAnchorTests targets []) (_ : DifferentiatedPacketBounds I.family I.evaluation),
      TrackedFamily V near growth I.family I.evaluation ∧
        ∃ B : ControlledPacketTests F b (P.admission a) ℕ,
          I.family = P.reading a B ∧ B.InAngularRooms ∧ V.carrier.Carries B := by
  let A := P.reading a X.family
  obtain ⟨E, bounds, held, lifts, H, names, covers⟩ := AimedTests.exists_evaluation_of_reserved P a X
  have atAnchor (q : ℕ) : X.time q = (X.family.test q).workingAnchor := by
    rw [X.working q]
    exact add_zero _
  have input (q : ℕ) : (A.test q).input (A.test q).workingAnchor = fun j => (targets.point (index q) j : ℂ) := by
    change (X.family.test q).input (X.family.test q).workingAnchor = _
    have value := X.input (fun q l => targets.flag.positive _ _) q
    rw [atAnchor q] at value
    rw [value, targets.point_eq]
  have atMarks (q : ℕ) (sign : Bool) : (E q).lift sign targets.firstBand = targets.lift (index q) := by
    rw [lifts q]
    exact X.target_lift q sign _ targets.firstBand_zero
  have carried : V.carrier.Carries X.family := V.carrier_carries.mpr
    ⟨X.tracked.rulesTo, fun i => (X.side_power i).le, X.tracked.references, X.taylor⟩
  let I : IndependentAnchorTests targets [] :=
    { subsequence := index
      strictMono := strict
      family := A
      evaluation := E
      comparisons := fun _ h => (List.not_mem_nil h).elim
      coverage := ⟨H, names, covers⟩
      anchor_input := input
      anchor_room := fun q sign => (A.test q).root_ray_of_anchor_le _ targets.firstBand_zero sign le_rfl
      anchor_lift := atMarks
      anchors_far := X.anchors_far
      threshold_clockFree := X.clock_free }
  exact ⟨I, bounds, held, X.family, rfl, X.angular, carried⟩

/-- The anchor targets of a literal request are served at the admission
of its selected answer. They still hit the same anchors and marks on
the literal reading. Source: `03-separation.tex:78–112,1335–1392`;
`04-calculus.tex:42–77,704–794`. -/
theorem PreparedScalarAnswers.exists_anchorFamily_atAdmission
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : (P.working a).ordinary.larger ⊆ near) (below : service.Below (P.admission a))
    (targets : PacketTargets C (P.working a)) :
    ∃ (I : IndependentAnchorTests targets []) (_ : DifferentiatedPacketBounds I.family I.evaluation),
      TrackedFamily V near growth I.family I.evaluation ∧
        ∃ B : ControlledPacketTests F b (P.admission a) ℕ,
          I.family = P.reading a B ∧ B.InAngularRooms ∧ V.carrier.Carries B := by
  let admissionTargets : PacketTargets C (P.admission a) := { targets with }
  obtain ⟨index, strict, ⟨X⟩⟩ := exists_testsAtTargets (R := P.admission a) service regime within below admissionTargets
  exact P.anchorFamily_of_admittedTests a targets strict X

/-- The selected frame's service at the admission of the scalar
suffices to read the literal anchor targets. Its trial lead is shared
by the tests with larger backsteps.
Source: `03-separation.tex:78–112,1335–1392`;
`04-calculus.tex:42–77,704–794`. -/
theorem PreparedScalarAnswers.exists_anchorFamily_atServedAdmission
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (regime : PacketRegimeWitness C₀)
    (neighbourhood : RealNeighbourhood V.chart near)
    (backgrounds : SlowBackgroundsIn V.chart near V.order)
    (slowOne : SlowBackgroundsIn V.chart near 1)
    (within : (P.working a).ordinary.larger ⊆ near)
    {jets : ℕ} (serve : ServesStartsLed V.chart V.mark V.order V.power near jets (P.admission a))
    (targets : PacketTargets C (P.working a)) :
    ∃ (I : IndependentAnchorTests targets []) (_ : DifferentiatedPacketBounds I.family I.evaluation),
      TrackedFamily V near growth I.family I.evaluation ∧
        ∃ B : ControlledPacketTests F b (P.admission a) ℕ,
          I.family = P.reading a B ∧ B.InAngularRooms ∧ V.carrier.Carries B := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt targets.firstBand.isLt
  obtain ⟨back, positive, aimed⟩ :=
    exists_aimedTests_of_service (V := V) neighbourhood backgrounds slowOne regime (P.admission a) within serve
  obtain ⟨paths⟩ := AimedPaths.exists_atAnchors targets.flag_saturated hm (B := back) positive.le
  obtain ⟨N, ⟨tests⟩⟩ := aimed (fun _ => le_rfl) paths
    (fun q j => targets.point q (Fin.castAdd k j)) targets.ordinary_range
  exact P.anchorFamily_of_admittedTests a targets
    (fun _ _ h => paths.strict (Nat.add_lt_add_right h N)) tests

/-- Store the literal states of the prepared scalar and use its admitted
answers for their continuations and for every requested anchor family.
Source: `03-separation.tex:78–112,1211–1287,1335–1392`;
`04-calculus.tex:42–77,223–241,704–794`. -/
def PreparedScalarAnswers.windowHistoryStates (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) :
    PolynomialHistoryStates (fun R => (P.cuts (first R)).plan (paid R)) growth where
  History := PreparedTrackedState near P
  state := PreparedTrackedState.state
  planned_joins := joins
  next := by
    intro h R extension _
    obtain ⟨reached, base, collars, window⟩ := h.continues service regime below R extension
    exact ⟨reached, base, fun sign j here next z hz _ => collars sign j here next hz, window⟩
  through := by
    intro R targets
    obtain ⟨I, bounds, held, _⟩ :=
      P.exists_anchorFamily_atAdmission (first R) service regime (within R) (below (first R)) targets
    exact ⟨I, bounds, fun q => PreparedTrackedState.ofMember (first R) bounds held.members q, fun _ => rfl⟩
  state_growth := fun h L fit => h.held.labels L fit

#print axioms PreparedScalarAnswers.exists_anchorFamily_atAdmission
#print axioms PreparedScalarAnswers.exists_anchorFamily_atServedAdmission
#print axioms PreparedScalarAnswers.windowHistoryStates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

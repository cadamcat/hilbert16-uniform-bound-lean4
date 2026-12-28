import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedAims
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets
/-! # The real probes of a prepared working plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 5000000 in
/-- The selected prepared probe stays on its real target sequence and
uses the same ordinary profile at its literal recording cut.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:91–112,1131–1166,1288–1299`;
`04-calculus.tex:42–77,704–794`. -/
theorem WindowReading.windowHistories_probes
    (P : WindowReading C)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (H : PacketAvailability C (fun R => (P.cuts (first R)).plan (paid R)))
    (record : P.Aims V near growth H)
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    {K : Set (ComplexSpace n)} (nbhd : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause H 2 growth
      (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) K := by
  intro A d M R₀ joinless
  obtain ⟨r, positive, ball⟩ := Metric.mem_nhds_iff.mp nbhd
  let O := Hilbert16.OrdinaryPacketPackages.ballRoom R₀.ordinary (r / 2) (half_pos positive)
  let R₁ := R₀.withRoom O
  let a := first R₁
  let W := P.working a
  have refines : R₁.Refines W := (paid R₁).refines
  have grows : R₀.GrowthExtension R₁ := {
    refines := ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl,
      le_rfl, le_rfl, inter_subset_left, inter_subset_left, fun _ h => h⟩
    retainedJoins := rfl
    derivatives := Subset.rfl
    maximumJoinEpsilon := rfl
    normalizations := rfl
    jetOrder := rfl
    taylorOrder := rfl
    backstep := rfl
    angularBufferPowers := rfl
    safeIntervalLength := rfl
    collarWindowConstant := rfl }
  have continuous : Continuous (fun t : Space n => fun j => (t j : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  refine ⟨{t | (fun j => (t j : ℂ)) ∈ W.ordinary.smaller}, W.ordinary.smaller_open.preimage continuous,
    W.ordinary.contains_germ, fun t here held => ?_⟩
  obtain ⟨s, strictS, Q, points⟩ := Hilbert16.PositivePackets.exists_fixed_ordinary_regime_targets C A
    (Target.independent C) (Target.dependent C) W t
    (P.ordinary a t (W.ordinary.closure_inside (subset_closure here))) here
  let earlierTargets : PacketTargets C (P.admission a) := { Q with }
  obtain ⟨σ, lead, strict, nonneg, recede, ⟨X₀⟩⟩ :=
    exists_testsBeforeTargets (R := P.admission a) service regime (within R₁) (below a) earlierTargets
  have ordinary : (fun q j => Q.point (σ q) (Fin.castAdd k j)) = fun _ => t := by
    funext q j
    rw [points, Fin.append_left]
  obtain ⟨X, lift, input⟩ : ∃ X : AimedTests V near (P.admission a) (fun _ => t)
      (fun q l => Q.flag.scale (σ q) (F.freeNode l)) lead,
      (∀ q, (X.seed q).lift true C.firstBand = Q.lift (σ q)) ∧
      ∀ q, (X.family.test q).input ((X.time q : ℝ) : ℂ) = fun j => (Q.point (σ q) j : ℂ) := by
    rw [← ordinary]
    refine ⟨X₀, fun q => X₀.target_lift q true _ C.firstBand_zero, fun q => ?_⟩
    have h := X₀.input (fun q l => Q.flag.positive _ _) q
    rwa [Q.point_eq] at h
  obtain ⟨Q', points', lifts'⟩ := Q.along (R₂ := W) Subset.rfl σ strict
  obtain ⟨S, family, _, tracked, growth, lifts, _, _, _⟩ :=
    record a X
  have times : (fun q => (S.family.test q).workingAnchor + lead q) = X.time := funext fun q => by
    rw [family]
    change (X.family.test q).workingAnchor + lead q = _
    rw [X.working q]
    rfl
  refine ⟨R₁, W, S, Q', lead, grows, refines, (joins R₁).trans joinless, fun z hz => ball ?_, here, nonneg, recede,
    fun q => ?_, fun q j => ?_, fun q => ?_, fun q => ?_, fun r ε radius small => ?_, fun q z => ?_,
    ⟨a, rfl, tracked⟩, growth R₁ refines, ?_, fun q => s (σ q), fun a c h => strictS (strict h), fun q => ?_⟩
  · have h := (refines.2.2.2.2.2.2.2.2.2.2.2.2.1 hz).2
    rwa [show 2 * (r / 2) = r by ring] at h
  · rw [family]
    exact (X.working q).symm
  · rw [points', points, Fin.append_left]
  · rw [congrFun times q, family]
    exact (input q).trans (funext fun j => by rw [points'])
  · exact (congrFun (congrFun (lifts q) true) C.firstBand).trans ((lift q).trans (lifts' q).symm)
  · filter_upwards [X.approaches nonneg radius small] with q late z real imag
    rw [family]
    change ‖(X.family.test q).ordinary.value z - _‖ < ε
    exact late z ((congrFun times q) ▸ real) imag
  · rw [family]
    change OrdinaryConstraint b M ((X.family.test q).ordinary.value z)
    rw [X.value]
    exact X.plane d M q held z
  · rw [times]
    exact valueOffsetProfile_of_tests (fun q => congrArg (fun A => A.test q) family)
      (AimedTests.slowProfile_onWindowReading P a X nonneg).toTestsValueOffsetProfile
  · funext j
    rw [points', points, Fin.append_right]
    rfl

#print axioms WindowReading.windowHistories_probes

theorem PreparedScalarAnswers.windowHistories_probes
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    {K : Set (ComplexSpace n)} (nbhd : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    let H := P.windowHistoryStates first paid joins service regime within below
    CertifiedRequestProbeGrowthClause H.availability 2 growth
      (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) K :=
  WindowReading.windowHistories_probes P.windowReading first paid _
    (P.windowReading_aims first paid joins service regime within below)
    joins service regime within below nbhd

#print axioms PreparedScalarAnswers.windowHistories_probes

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

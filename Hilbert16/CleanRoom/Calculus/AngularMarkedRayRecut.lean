import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularForwardRayThreshold
import Hilbert16.CleanRoom.Calculus.AngularMarkedCarriage
import Hilbert16.CleanRoom.Calculus.AngularReanchorFamily
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Marked recuts at a fixed distance from the reading columns

A farther rate and gap threshold pays the free-ray fit from each
new cut on. The recut uses the same free and ordinary functions.
Source: 02-flags.tex:288–336,352–364,389–419;
03-separation.tex:91–112; 04-calculus.tex:42–77,735–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {near : Set (ComplexSpace n)}

private def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.onReanchor
    {T : PacketTest F n b W} (E : PacketFlagEvaluation C T) {anchor : ℝ} (later : T.workingAnchor ≤ anchor) :
    PacketFlagEvaluation C (T.reanchor anchor later) :=
  { lift := E.lift
    root_lifts := E.root_lifts
    background := fun sign j l =>
      (E.background sign j l).restrict (fun _ hz => T.reanchor_domain_subset anchor later hz)
    logarithm := fun sign j l =>
      (E.logarithm sign j l).restrict (fun _ hz => T.reanchor_domain_subset anchor later hz)
    background_lift := E.background_lift
    logarithm_lift := E.logarithm_lift
    background_identity := fun sign j l z hz => E.background_identity sign j l z (T.reanchor_domain_subset anchor later hz)
    logarithm_identity := fun sign j l z hz => E.logarithm_identity sign j l z (T.reanchor_domain_subset anchor later hz)
    cutoffDomain := E.cutoffDomain
    cutoff := E.cutoff }

private theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinWindowControls.reindexForWindow {T : FamilyControls m}
    (controls : A.WithinWindowControls T) {κ : Type} (index : κ → ι) :
    TerminalStripMode.familyWithin .bounded (A.reindex index) := by
  obtain ⟨taylor, _, _⟩ := controls.jets
  refine ControlledPacketTests.exists_windowControls
    ⟨T.angles, controls.hard.side, fun i => controls.hard.rooms (index i)⟩
    (fun i => controls.explicit (index i)) (fun i => controls.floor (index i))
    (fun i => controls.buffers (index i)) ⟨?_⟩
  exact {
    constant := taylor.constant
    constant_positive := taylor.constant_positive
    smallJets := taylor.smallJets
    real_jet_bound := fun i => taylor.real_jet_bound (index i)
    positive_jet_small := fun L i => taylor.positive_jet_small L (index i)
    comparison := fun i => taylor.comparison (index i) }

set_option maxHeartbeats 6500000 in
/-- A fixed distance behind the target points gives a family of
restarted seeds carried by the marked chart. The cutoff markers and
test angles belong to their original members. -/
theorem exists_markedRecutsBeforeColumns (V : ServedChart K)
    (background : C.background = V.chart.background) (logarithm : C.logarithm = V.chart.logarithm)
    (room : RealNeighbourhood V.chart near) (fit : W.ordinary.larger ⊆ near)
    (regime : PacketRegimeWitness C) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (mark : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog)
    (T : FamilyControls m) (controls : A.WithinWindowControls T)
    (powers : ∀ i, (A.test i).geometry.sidePower ≤ V.power)
    (distance : ℝ) (distance0 : 0 < distance) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ (i : ℕ → ι) (z : ℕ → ℂ),
        (∀ q, (A.test (i q)).geometry.commonStart + distance + 2 ≤ (z q).re) →
        (∀ᶠ q in atTop, H.Ready (A.test (i q)).path (z q).re) →
      ∃ (N : ℕ) (reseed : ∀ q, (A.test (i (q + N))).workingAnchor ≤ (z (q + N)).re - distance + W.backstep),
        let B := (A.reindex (fun q => i (q + N))).reanchor
          (fun q => (z (q + N)).re - distance + W.backstep) reseed
        V.carrier.Carries B ∧ TerminalStripMode.familyWithin .bounded B := by
  obtain ⟨H₀, common₀, inFar⟩ := controlledFamily_farFree regime.flag_saturated A
    (fun i => (controls.explicit i).tuned) V.level_nonneg
  obtain ⟨H₁, common₁, forward⟩ := exists_commonFar_onForwardRays A H₀ common₀ C.firstBand
  obtain ⟨steps, enough⟩ := exists_nat_gt (distance / W.backstep)
  have steps0 : 0 < (steps : ℝ) := (div_pos distance0 W.backstep_positive).trans enough
  let c := distance / (steps : ℝ)
  have c0 : 0 ≤ c := (div_pos distance0 steps0).le
  have short : c < W.backstep := by
    exact (div_lt_iff₀ steps0).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ W.backstep_positive).mp enough)
  have equal : (steps : ℝ) * c = distance := by
    dsimp only [c]
    field_simp [steps0.ne']
  let shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated regime.flag_saturated
  obtain ⟨H, common, before⟩ := LeftSlack.far_ready_before_steps_cut c0 short
    (LeftSlack.back_consecutive shape c0 short controls.floor) H₁ common₁ steps
  refine ⟨H, common, fun i z lead ready => ?_⟩
  obtain ⟨N, readyN⟩ := Filter.eventually_atTop.mp ready
  have reanchor (q : ℕ) :
      (A.test (i (q + N))).workingAnchor ≤ (z (q + N)).re - distance + W.backstep := by
    have past := lead (q + N)
    rw [(A.test (i (q + N))).geometry_backstep] at past
    linarith
  let original := A.reindex (fun q => i (q + N))
  let B := original.reanchor (fun q => (z (q + N)).re - distance + W.backstep) reanchor
  obtain ⟨controls', known⟩ := controls.reindexForWindow (fun q => i (q + N))
  have updated : B.WithinWindowControls controls' := known.reanchor _ reanchor
  have far (q : ℕ) : FreeRay V.chart (B.test q).path ((B.test q).workingAnchor - W.backstep) := by
    intro t past
    let j := i (q + N)
    let u := (z (q + N)).re
    have after : u - distance < t := by
      change u - distance + W.backstep - W.backstep < t at past
      linarith
    have lead' : (A.test j).geometry.commonStart + distance + 2 ≤ u := lead (q + N)
    have earlier : (A.test j).geometry.commonStart < u - distance := by linarith
    have atRead : H₁.Ready (A.test j).path (u - distance) := by
      rw [← equal]
      exact before j u (by rw [equal]; linarith) (readyN (q + N) (Nat.le_add_left _ _))
    exact V.region (inFar j t (by rw [← (A.test j).geometry_backstep]; linarith)
      (forward j (u - distance) earlier atRead t after.le))
  let markedSeed (q : ℕ) : PacketFlagEvaluation C (B.test q) :=
    (seed (i (q + N))).onReanchor (reanchor q)
  have taylor : Nonempty (OrdinaryTaylorControl B W.taylorOrder) := by
    obtain ⟨jets, _, _⟩ := updated.jets
    exact ⟨jets⟩
  refine ⟨N, reanchor, ?_, ⟨controls', updated⟩⟩
  exact V.carries_of_markedFreeRay background logarithm room fit markedSeed
    (fun q => mark (i (q + N))) updated.explicit (fun q => powers (i (q + N))) taylor far

#print axioms exists_markedRecutsBeforeColumns

end Hilbert16.CleanRoom

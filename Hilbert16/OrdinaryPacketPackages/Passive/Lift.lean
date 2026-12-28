import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Path
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePathFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushFacts
/-!
# Lifting tests and evaluations to the passive extension

An old test of an old working request is extended to a test of a new working
request by an extended ordinary test whose projection is the old ordinary
value (for anchors and path states: the old test with a passive path appended;
for responses: the ordinary test of the new family member). The path, the
angular geometry and the backsteps are the old ones; the working anchor may
move to the right. An old evaluation along the old test is an evaluation of the
pulled core along the extended test, with zero jets along passive slots.
Source: 04-calculus.tex:40–77,90–109,1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- An old ordinary test with a passive path appended. -/
def passiveLiftOrdinary {b : Space n} (r : Space q) {N : ℕ} (O : OrdinaryTest n b N)
    (d : PassiveDatum n q) : OrdinaryTest (n + q) (Fin.append b r) N where
  domain := passiveLiftDomain O d
  domain_open := (passivePathFacts n q b r N O d).1
  value z := Fin.append (O.value z) (passivePath b r d O.value z)
  holomorphic := (passivePathFacts n q b r N O d).2.1
  real_symmetric := (passivePathFacts n q b r N O d).2.2.1
  start := max O.start d.pole
  halfWidth := O.halfWidth
  halfWidth_positive := O.halfWidth_positive
  forward_domain := (passivePathFacts n q b r N O d).2.2.2.1
  real_reference u := Fin.append (O.real_reference u) (passivePathReal b r d O.real_reference u)
  real_agreement := (passivePathFacts n q b r N O d).2.2.2.2.1
  return_to_germ := (passivePathFacts n q b r N O d).2.2.2.2.2.1
  slow_jets := (passivePathFacts n q b r N O d).2.2.2.2.2.2

/-- Extend an old test of an old request `W` to a test of the working request
of `R` over `W`, by an extended ordinary test, keeping its path and geometry
and retaining its working anchor `wa`. -/
def passiveExtendTest {b : Space n} {r : Space q} {W : PacketRequest m n k b}
    (U : PacketTest F n b W) (R : PacketRequest m (n + q) k (Fin.append b r))
    (O : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder) (wa : ℝ)
    (hwa : U.workingAnchor = wa)
    (hrange : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
      z ∈ O.domain ∧ O.value z ∈ (passiveWorkingRequest r R W).ordinary.larger)
    (hstart : O.start ≤ wa - W.backstep) :
    PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W) where
  path := U.path
  ordinary := O
  workingAnchor := wa
  working_anchor_after_tuning := U.working_anchor_after_tuning.trans_eq hwa
  geometry := U.geometry
  geometry_order := U.geometry_order
  side_weight_guard := U.side_weight_guard
  join_epsilon_guard := U.join_epsilon_guard
  full_ordinary_range := fun sign j z hz _ => hrange sign j z hz
  backstep_room := hstart
  path_backstep := U.path_backstep.trans_eq (congrArg (· - W.backstep) hwa)
  geometry_backstep := U.geometry_backstep.trans (congrArg (· - W.backstep) hwa)

/-- An old evaluation gives an evaluation of the pulled function along inputs
projecting to the old inputs. -/
def passiveLiftLifted {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} {input' : ℂ → ComplexSpace ((n + q) + k)}
    (hinput : ∀ z, passiveInputProjection (𝕜 := ℂ) n q k (input' z) = input z)
    (V : LiftedEvaluation g D input) : LiftedEvaluation (passivePull n q k g) D input' where
  lift := V.lift
  jet := passiveLiftedJet n q k V.jet
  locally_represented := (passivePushFacts n q k).2.2.2.2.1 g D input input' hinput V

theorem passiveExtendTest_input {b : Space n} {r : Space q} {W : PacketRequest m n k b}
    (U : PacketTest F n b W) (R : PacketRequest m (n + q) k (Fin.append b r))
    (O : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder) (wa : ℝ)
    (hwa : U.workingAnchor = wa)
    (hrange : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
      z ∈ O.domain ∧ O.value z ∈ (passiveWorkingRequest r R W).ordinary.larger)
    (hstart : O.start ≤ wa - W.backstep)
    (hval : ∀ z, passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value z) = U.ordinary.value z)
    (z : ℂ) :
    passiveInputProjection (𝕜 := ℂ) n q k ((passiveExtendTest U R O wa hwa hrange hstart).input z) =
      U.input z := by
  change passiveInputProjection (𝕜 := ℂ) n q k
      (Fin.append (O.value z) (fun j => Complex.exp (U.path.freeLog z j))) =
    Fin.append (U.ordinary.value z) (fun j => Complex.exp (U.path.freeLog z j))
  rw [(passivePushFacts n q k).2.2.1, hval]

/-- An old evaluation along an old test is an evaluation of the passively
extended core along the extended test. -/
def passiveLiftEvaluation {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {O : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder} {wa : ℝ}
    {hwa : U.workingAnchor = wa}
    {hrange : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
      z ∈ O.domain ∧ O.value z ∈ (passiveWorkingRequest r R W).ordinary.larger}
    {hstart : O.start ≤ wa - W.backstep}
    (hval : ∀ z, passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value z) = U.ordinary.value z)
    (E : PacketEvaluation P.core U) :
    PacketEvaluation (passiveCore P q r) (passiveExtendTest U R O wa hwa hrange hstart) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := passiveLiftLifted
    (passiveExtendTest_input U R O wa hwa hrange hstart hval) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := fun sign j α ha _ hz =>
    E.requested_band sign j α ha ⟨hz.1, (sub_le_sub_right hwa.le W.backstep).trans hz.2.1, hz.2.2⟩
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := passiveLiftLifted
    (passiveExtendTest_input U R O wa hwa hrange hstart hval) (E.background sign j l)
  logarithm sign j l := passiveLiftLifted
    (passiveExtendTest_input U R O wa hwa hrange hstart hval) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity sign j l z hz :=
    ((passivePushFacts n q k).2.2.2.2.2.1 _ z).trans (E.background_identity sign j l z hz)
  logarithm_identity sign j l z hz :=
    ((passivePushFacts n q k).2.2.2.2.2.1 _ z).trans (E.logarithm_identity sign j l z hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α := passiveLiftLifted
    (passiveExtendTest_input U R O wa hwa hrange hstart hval) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value l sign j word z hz :=
    (passivePushFacts n q k).2.2.2.2.2.2.1 _ _ z
      (fun v => E.background_zero_value l sign j v z hz) word
  requested_domains := by
    intro v hv ho
    have old := E.requested_domains v hv ho
    have hsub : (passiveExtendTest U R O wa hwa hrange hstart).admittedRegion E.coverageThreshold
        v.sign v.owner v.region ⊆ U.admittedRegion E.coverageThreshold v.sign v.owner v.region :=
      fun _ hz => ⟨hz.1, (sub_le_sub_right hwa.le W.backstep).trans hz.2.1, hz.2.2⟩
    cases hn : v.backgroundNode <;> simp only [hn] at old ⊢ <;> exact hsub.trans old
  cutoffDomain := E.cutoffDomain
  cutoff c := passiveLiftLifted
    (passiveExtendTest_input U R O wa hwa hrange hstart hval) (E.cutoff c)

end Hilbert16.OrdinaryPacketPackages

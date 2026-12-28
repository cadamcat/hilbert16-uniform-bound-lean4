import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Pushing new tests and evaluations to the old core

A test of a pulled request at the new germ point is carried back to the old
request by the forward affine change; an evaluation of the transported core
along it is an evaluation of the old core along the carried test, with the jets
expanded by the inverse change.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

theorem complexAffinePacketInput_left_inv (x : ComplexSpace (n + k)) :
    complexAffinePacketInput k c b L.symm (complexAffinePacketInput k b c L x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [complexAffinePacketInput_ordinary]
    have : (fun l => complexAffinePacketInput k b c L x (Fin.castAdd k l)) =
        complexAffineOrdinary b c L (fun l => x (Fin.castAdd k l)) :=
      funext fun l => complexAffinePacketInput_ordinary b c L x l
    rw [this, complexAffineOrdinary_left_inv]
  · rw [complexAffinePacketInput_free, complexAffinePacketInput_free]

theorem complexAffinePacketInput_right_inv (x : ComplexSpace (n + k)) :
    complexAffinePacketInput k b c L (complexAffinePacketInput k c b L.symm x) = x := by
  have h := complexAffinePacketInput_left_inv c b L.symm x
  simpa using h

/-- An evaluation of a pulled function gives an evaluation of the function along
the image inputs. -/
def pushLifted {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input input' : ℂ → ComplexSpace (n + k)}
    (hinput : ∀ z, complexAffinePacketInput k b c L (input' z) = input z)
    (V : LiftedEvaluation (affinePull b c L g) D input') : LiftedEvaluation g D input where
  lift := V.lift
  jet := expandJet L.symm V.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := V.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    obtain ⟨hdom, hjet⟩ := hrep w hw
    have hdom' : input w ∈ g.domain r := by rw [← hinput]; exact hdom
    refine ⟨hdom', fun word => ?_⟩
    have hpt : complexAffinePacketInput k c b L.symm (input w) = input' w := by
      rw [← hinput, complexAffinePacketInput_left_inv]
    have hfun : (g.value r ∘ complexAffinePacketInput k b c L) ∘
        complexAffinePacketInput k c b L.symm = g.value r :=
      funext fun x => by simp only [Function.comp_apply, complexAffinePacketInput_right_inv]
    rw [← hfun, complexIndependentJet_affine c b L.symm
      (g := g.value r ∘ complexAffinePacketInput k b c L) ((affinePull b c L g).domain_open r)
      ((affinePull b c L g).smooth r) word (input w) (by rw [hpt]; exact hdom), hpt]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hjet]
    rfl

@[simp] theorem pushLifted_lift {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input input' : ℂ → ComplexSpace (n + k)}
    (hinput : ∀ z, complexAffinePacketInput k b c L (input' z) = input z)
    (V : LiftedEvaluation (affinePull b c L g) D input') :
    (pushLifted b c L hinput V).lift = V.lift := rfl

/-- Carry a test of a pulled request back to the old request. -/
def pushPacketTest {W : PacketRequest m n k b} (T : PacketTest F n c (pullRequest b c L W)) :
    PacketTest F n b W where
  path := T.path
  ordinary := affineOrdinaryTest c b L.symm T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := by
    intro sign j z hz _
    obtain ⟨hdom, hval⟩ := T.room_ordinary_range hz
    refine ⟨hdom, ?_⟩
    change complexAffineOrdinary b c L.symm.symm (T.ordinary.value z) ∈ W.ordinary.larger
    simp only [ContinuousLinearEquiv.symm_symm]
    exact hval
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem pushPacketTest_input {W : PacketRequest m n k b}
    (T : PacketTest F n c (pullRequest b c L W)) (z : ℂ) :
    complexAffinePacketInput k b c L (T.input z) = (pushPacketTest b c L T).input z := by
  change complexAffinePacketInput k b c L
      (Fin.append (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j))) =
    Fin.append (complexAffineOrdinary b c L.symm.symm (T.ordinary.value z))
      (fun j => Complex.exp (T.path.freeLog z j))
  rw [complexAffinePacketInput_append]
  simp

/-- Carry a controlled family of a pulled request back to the old request. -/
def pushControlled {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F c (pullRequest b c L W) ι) : ControlledPacketTests F b W ι :=
  { pullControlled c b L.symm A with test := fun i => pushPacketTest b c L (A.test i) }

variable {C : PacketCore Tag F n b}

/-- An evaluation of the transported core along a test of a pulled request is an
evaluation of the old core along the carried test. -/
def pushEvaluation {W : PacketRequest m n k b} {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketEvaluation (affineCore b c L C) T) :
    PacketEvaluation C (pushPacketTest b c L T) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := pushLifted b c L (pushPacketTest_input b c L T) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := pushLifted b c L (pushPacketTest_input b c L T) (E.background sign j l)
  logarithm sign j l := pushLifted b c L (pushPacketTest_input b c L T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.background sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.logarithm sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.logarithm_identity sign j l z hz
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    pushLifted b c L (pushPacketTest_input b c L T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := by
    intro l sign j word z hz
    change expandJet L.symm _ word z = expandJet L.symm _ word z
    exact expandJet_congr L.symm (fun w => E.background_zero_value l sign j w z hz) word
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff r := pushLifted b c L (pushPacketTest_input b c L T) (E.cutoff r)

end Hilbert16.OrdinaryPacketPackages

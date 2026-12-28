import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePullGeometry
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineMove
import Hilbert16.CleanRoom.Calculus.PreparedRoutePassiveMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteSectionMove
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassivePull
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.ZeroSection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # Realizations of ordinary moves from scheduled records -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Move

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.OrdinaryProducers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private affine_compatible from Hilbert16.CleanRoom.Calculus.PreparedRouteAffineMove
open private passive_samples_prepared from Hilbert16.CleanRoom.Calculus.PreparedRoutePassiveMove
open scoped Topology

section

variable {Tag : Type} {m n k d q : ℕ} {F : FlagSignature m k} {b c : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {r : Space q} {u : ℕ → Space q}

/-- The selected affine cores and their reserved record give the move
on the original anchors carried by the inverse affine map.
Source: `04-calculus.tex:95–127,223–241,1121–1133`; `05-elimination.tex:710–722`. -/
def ScheduledPreparedMove.affine_of_record (L : Space n ≃L[ℝ] Space n)
    (compatible : Compatible (Y 0).core (fun i => (Y i).core))
    (domains : ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain)
    (record : ScheduledPreparedRecorded (affineCore b c L (Y 0).core)
      (fun i => affineCore b c L (Y i).core)) :
    ScheduledPreparedMove (.affine b c L) Y B where
  cores := fun i => affineCore b c L (Y i).core
  prepared := record
  compatible := affine_compatible L compatible domains
  domains i := congrArg (fun U : Set (Space (n + k)) => affinePacketInput k b c L ⁻¹' U) (domains i)
  pulled i := Move.affine_pull c L (Y i)
  clock := id
  strict := strictMono_id
  along := ⟨pushRegime b c L B, rfl⟩

#print axioms ScheduledPreparedMove.affine_of_record

/-- The selected passive list record realizes a prepared ordinary
extension on the original anchors with the chosen convergent passive
coordinates inserted.
Source: `04-calculus.tex:95–109,223–241,1121–1133`; `05-elimination.tex:254–262`. -/
def ScheduledPreparedMove.passive_of_record (conv : Tendsto u atTop (𝓝 r)) (ready : ScheduledPreparedRawReady Y)
    (record : ScheduledPreparedRecorded (passiveCore (Y 0) q r) (fun i => passiveCore (Y i) q r)) :
    ScheduledPreparedMove (.passive b r u conv) Y B where
  cores := fun i => passiveCore (Y i) q r
  prepared := record
  compatible := by
    intro i
    have domain : (passiveCore (Y i) q r).realDomain = (passiveCore (Y 0) q r).realDomain :=
      congrArg (fun D => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' D) (ready.2.2.2 i)
    have compat := ready.2.2.1 i
    refine ⟨?_, ?_, ?_, ?_, domain.subset,
      fun R => ⟨R, R.refines_refl, fun X => Eventually.of_forall fun a => ?_⟩⟩
    · exact congrArg (fun g => fun j => passiveAtlas r (g j)) compat.backgroundAtlas
    · exact congrArg (fun g => fun sign j l => passivePull n q k (g sign j l)) compat.background
    · exact congrArg (fun g => fun sign j l => passivePull n q k (g sign j l)) compat.logarithm
    · exact congrArg (fun g => g ∘ passiveInputProjection (𝕜 := ℝ) n q k) compat.lift
    · exact domain.symm ▸ X.point_admissible a
  domains i := congrArg (fun D => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' D) (ready.2.2.2 i)
  pulled i := Move.passive_pull r u conv (Y i) (ready.1.complex i)
  clock := id
  strict := strictMono_id
  along := passive_samples_prepared conv

#print axioms ScheduledPreparedMove.passive_of_record

end

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) 0}
  {B : PacketRegimeWitness (Y 0).core}

/-- The selected prepared list on the literal zero section supplies the
ordinary move with its projected reference sequence.
Source: `04-calculus.tex:95–109,223–241,1089–1105`; `05-elimination.tex:723–748`. -/
theorem ScheduledPreparedMove.section_of_record
    (ready : ScheduledPreparedRawReady Y)
    (record : ScheduledPreparedRecorded (sectionCore (Y 0).core) (fun i => sectionCore (Y i).core)) :
    Nonempty (ScheduledPreparedMove (.section n) Y B) := by
  have domains (i : Fin (d+1)) :
      (sectionCore (Y i).core).realDomain = (sectionCore (Y 0).core).realDomain :=
    congrArg (fun U => sectionInputMap (n := n) (k := k) ⁻¹' U) (ready.2.2.2 i)
  have compatible : Compatible (sectionCore (Y 0).core) (fun i => sectionCore (Y i).core) := by
    intro i
    have old := ready.2.2.1 i
    refine ⟨?_, ?_, ?_, ?_, (domains i).subset,
      fun R => ⟨R, R.refines_refl, fun X => Eventually.of_forall fun j => ?_⟩⟩
    · exact congrArg (fun g => fun j => pullbackAtlas (g j)) old.backgroundAtlas
    · exact congrArg (fun g => fun s j l => (g s j l).linearPullback (complexZeroSection n k)) old.background
    · exact congrArg (fun g => fun s j l => (g s j l).linearPullback (complexZeroSection n k)) old.logarithm
    · exact congrArg (fun g => g ∘ sectionInputMap (n := n) (k := k)) old.lift
    · exact (domains i).symm ▸ X.point_admissible j
  obtain ⟨s, strict, along⟩ := prepared_section_samples (Y := Y) B
  exact ⟨⟨fun i => sectionCore (Y i).core, record, compatible, domains, fun i => Move.section_pull_visible (Y i),
    s, strict, along⟩⟩

/-- The projected reference is an exact hit whenever its original last
ordinary coordinate is zero.
Source: `05-elimination.tex:723–748`. -/
theorem ScheduledPreparedMove.section_hit
    (move : ScheduledPreparedMove (.section n) Y B) (a : ℕ)
    (zero : B.point (move.clock a) (Fin.castAdd k (Fin.last n)) = 0) :
    (move.scalarMap 0).map (move.regime.point a) = B.point (move.clock a) := by
  have read : move.regime.point a = remove n k (B.point (move.clock a)) :=
    congrFun move.along.choose_spec a
  change insert n k (move.regime.point a) = _
  rw [read, insert_remove _ zero]

#print axioms ScheduledPreparedMove.section_of_record
#print axioms ScheduledPreparedMove.section_hit

end Hilbert16.CleanRoom.Move

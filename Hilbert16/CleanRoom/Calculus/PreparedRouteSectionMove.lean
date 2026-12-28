import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ZeroSection
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # The prepared move on the ordinary zero section -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.OrdinaryProducers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) 0}
  {B : PacketRegimeWitness (Y 0).core}

/-- The actual projected observations have a saturated regime in the
literal zero-section core on a selected clock.
Source: `04-calculus.tex:95–109,223–241`; `05-elimination.tex:723–748`. -/
theorem prepared_section_samples (B : PacketRegimeWitness (Y 0).core) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (sectionCore (Y 0).core) ((Move.section n).sample k (B.point ∘ s)) := by
  let W := sectionCore (Y 0).core
  let x := remove n k ∘ B.point
  have ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 (0 : Space n)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [x, Function.comp_apply, remove, Fin.append_left, Pi.zero_apply] using
      tendsto_pi_nhds.mp B.ordinary_converges i.castSucc
  have free (a : ℕ) (i : Fin k) : x a (Fin.natAdd n i) = B.point a (Fin.natAdd (n + 1) i) := by
    simp only [x, Function.comp_apply, remove, Fin.append_right]
  have room : ∀ᶠ a in atTop, x a ∈ W.realDomain := by
    filter_upwards [ord.eventually (W.ordinaryDomain_open.mem_nhds W.ordinary_contains)] with a ha
    apply (W.real_domain_product _).mpr
    have domain : W.freeDomain = (Y 0).core.freeDomain := rfl
    refine ⟨ha, ?_⟩
    simp only [domain, free]
    exact (((Y 0).core.real_domain_product _).mp (B.admissible a)).2
  exact regimeAt_of_free_tail B W x room ord free

/-- The selected prepared list on the literal zero section supplies the
ordinary move with its projected reference sequence.
Source: `04-calculus.tex:95–109,223–241,1089–1105`; `05-elimination.tex:723–748`. -/
theorem PreparedMove.section_of_record
    {laterOld : PacketRequest m (n+1) k (0 : Space (n+1)) →
      PacketRequest m (n+1) k (0 : Space (n+1)) → Prop}
    {laterNew : PacketRequest m n k (0 : Space n) → PacketRequest m n k (0 : Space n) → Prop}
    (ready : PreparedRawReady laterOld Y)
    (record : PreparedRecorded laterNew (sectionCore (Y 0).core) (fun i => sectionCore (Y i).core)) :
    Nonempty (PreparedMove laterNew (.section n) Y B) := by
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
theorem PreparedMove.section_hit
    {later : PacketRequest m n k (0 : Space n) → PacketRequest m n k (0 : Space n) → Prop}
    (move : PreparedMove later (.section n) Y B) (a : ℕ)
    (zero : B.point (move.clock a) (Fin.castAdd k (Fin.last n)) = 0) :
    (move.scalarMap 0).map (move.regime.point a) = B.point (move.clock a) := by
  have read : move.regime.point a = remove n k (B.point (move.clock a)) :=
    congrFun move.along.choose_spec a
  change insert n k (move.regime.point a) = _
  rw [read, insert_remove _ zero]

#print axioms PreparedMove.section_of_record
#print axioms PreparedMove.section_hit

end Hilbert16.CleanRoom.Move

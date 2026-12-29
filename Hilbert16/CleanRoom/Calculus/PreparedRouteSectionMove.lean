import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.SectionVisible
/-! # The prepared move on the ordinary zero section -/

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

end Hilbert16.CleanRoom.Move

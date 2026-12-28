import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # A single ordinary ball serving the inputs at all earlier positions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source}

theorem sourceBall_mono {r t : ℝ} (le : r ≤ t) (a : ℕ) :
    E.sourceBall r a ⊆ E.sourceBall t a :=
  fun _ h => ⟨ball_subset_ball le h.1, h.2⟩

private theorem finite_balls (ps : List (ScheduledPreparedPosition source (E.n + E.k)))
    (test : ∀ p ∈ ps, E.SendsBalls p.before p.input p.index)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ p ∈ ps,
      MapsTo p.input (E.sourceBall r a) (p.before.sourceBall ε (p.index a)) := by
  induction ps with
  | nil => exact ⟨1, one_pos, Eventually.of_forall fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons p ps ih =>
    obtain ⟨r, hr, first⟩ := test p List.mem_cons_self ε positive
    obtain ⟨t, ht, later⟩ := ih (fun q hq => test q (List.mem_cons_of_mem _ hq))
    refine ⟨min r t, lt_min hr ht, ?_⟩
    filter_upwards [first, later] with a head tail q hq x hx
    rcases List.mem_cons.mp hq with rfl | rest
    · exact head (sourceBall_mono (min_le_left _ _) a hx)
    · exact tail q rest (sourceBall_mono (min_le_right _ _) a hx)

/-- Choose the final ordinary ball before choosing a suffix or a
derivative. Its image lies within the prescribed absolute distance of
each preceding sample, keeping every original free value.
Source: `05-elimination.tex:233–269,387–400,436–443,495–506`. -/
theorem NoCut.prefix_ball (uncut : E.NoCut) (ε : ℝ) (positive : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ∀ᶠ a in atTop,
      E.sourceBall r a ⊆ E.field.core.realDomain ∧
        ∀ p ∈ E.path, MapsTo p.input (E.sourceBall r a) (p.before.sourceBall ε (p.index a)) := by
  obtain ⟨t, ht, legal⟩ := uncut.sourceBall
  obtain ⟨r, hr, maps⟩ := finite_balls (E := E) E.path (E.chain.suffix_balls uncut) ε positive
  refine ⟨min ε (min t r), lt_min positive (lt_min ht hr), min_le_left _ _, ?_⟩
  filter_upwards [legal, maps] with a inside sends
  exact ⟨(sourceBall_mono ((min_le_right _ _).trans (min_le_left _ _)) a).trans inside,
    fun p hp _ hx => sends p hp (sourceBall_mono ((min_le_right _ _).trans (min_le_right _ _)) a hx)⟩

#print axioms NoCut.prefix_ball

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint

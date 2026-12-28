import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Sequence tests on a fixed independent neighborhood -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- Estimates with the current width at each point can be tested
along every sequence of nearby inputs. No fixed comparison of that
width with the width at the original anchors is required.
Source: `05-elimination.tex:295–304,383–386,436–443`. -/
theorem source_of_sequences {test : Space (D.n + D.k) → Prop}
    (all : ∀ (s : ℕ → ℕ) (z : ℕ → Space (D.n + D.k)), StrictMono s → D.NearSamples s z →
      ∀ᶠ a in atTop, test (z a)) : ∀ᶠ x in D.sourceFilter, test x := by
  by_contra absent
  have bad (p : ℕ) : ∃ᶠ a in atTop, ∃ x ∈ D.sourceBall (1 / ((p : ℝ) + 1)) a, ¬ test x := by
    by_contra no
    apply absent
    rw [not_frequently] at no
    refine D.source_eventually.mpr ⟨1 / ((p : ℝ) + 1), by positivity, ?_⟩
    exact no.mono fun a h x hx => of_not_not fun failure => h ⟨x, hx, failure⟩
  obtain ⟨s, hs, chosen⟩ := extraction_forall_of_frequently bad
  choose z close fails using chosen
  have near : D.NearSamples s z := by
    intro ε pos
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds pos)] with a ha
    exact sourceBall_mono ha.le _ (close a)
  obtain ⟨a, holds⟩ := (all s z hs near).exists
  exact fails a holds

theorem near_self (D : ScheduledPreparedEndpoint source) : D.NearSamples id D.anchors.point :=
  fun _ pos => Eventually.of_forall fun _ => ⟨mem_ball_self pos, fun _ => rfl⟩

#print axioms source_of_sequences
#print axioms near_self

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint

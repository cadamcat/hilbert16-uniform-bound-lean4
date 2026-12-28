import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # Two closed starts in succession

Two closed starts compose to a closed start, and tests which hold along the
regimes of each compose along the regimes of the composite: the second start
matches its charts near every late point of a regime, and admits every regime
of its new chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The unchanged comparison matches its chart with itself on the open room. -/
theorem identity_matchesAlongFree (D : Endpoint source) : (Retention.identity D).MatchesAlongFree := by
  intro W
  refine Eventually.of_forall fun a _ => ?_
  filter_upwards [D.field.core.realDomain_open.mem_nhds (W.admissible a)] with x hx
  refine ⟨hx, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [Retention.identity_project]
    exact hx
  · rw [Retention.identity_project]
  · rw [Retention.identity_project]
    rfl
  · rw [Retention.identity_project]
    rfl

/-- A closed start of either strength is passive. -/
theorem Closed.passive {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : p.Passive := by
  cases h with
  | unchanged X => exact identity_passive X
  | stage here _ => exact here.2.1

/-- The clock of a closed start of either strength grows strictly. -/
theorem Closed.strictMono {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : StrictMono s := by
  cases h with
  | unchanged _ => exact strictMono_id
  | stage here _ => exact here.1.1

/-- Two closed starts in succession: the composite is closed, and tests along
the regimes of each part hold together along the regimes of the composite.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,295–332`. -/
theorem composedStart_closed (solved : SolvedRoomCofinal source) {E D J : Endpoint source}
    (g : Retention E D) (q : Retention D J) (s t : ℕ → ℕ) (hg : g.Closed s) (hq : q.Closed t) :
    (g.compose q).Closed (s ∘ t) ∧
      ∀ (test₁ : Space (D.n+D.k) → Prop) (test₂ : Space (J.n+J.k) → Prop),
        g.AlongFree test₁ → q.AlongFree test₂ →
          (g.compose q).AlongFree fun z => test₂ z ∧ test₁ (q.project z) := by
  refine ⟨Closed.compose_closed solved hg hq, fun test₁ test₂ first second => ?_⟩
  have hh : q.MatchesAlongFree := by
    cases hq with
    | unchanged _ => exact identity_matchesAlongFree _
    | stage here _ => exact here.2.2.1
  exact first.compose second hh ((Closed.admitsAll solved _ le_rfl hq).admitsThrough g)

#print axioms identity_matchesAlongFree
#print axioms Closed.passive
#print axioms Closed.strictMono
#print axioms composedStart_closed

end Hilbert16.CleanRoom.Retention

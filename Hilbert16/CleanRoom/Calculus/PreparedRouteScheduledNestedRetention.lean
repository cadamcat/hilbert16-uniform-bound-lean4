import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledIdentityHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Composing the retests of an independent earlier product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  (q : ScheduledPreparedRetention D J)



theorem comp_position (i : Fin (E.n+E.k)) :
    (p.comp q).position i = q.position (p.position i) := by
  induction i using Fin.addCases <;> simp only [position, Fin.addCases_left, Fin.addCases_right] <;> rfl

theorem comp_fresh {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position) :
    q.position ξ ∉ range (p.comp q).position := by
  rintro ⟨i, eq⟩
  rw [p.comp_position] at eq
  exact fresh ⟨i, q.position_injective eq⟩

variable {p q}

theorem Chronological.iterated {s : ℕ → ℕ} {compare : SlotComparison source}
    (whole : p.Chronological s compare) : Iterated E p := by
  exact (Iterated.start (E := E)).next whole

theorem Iterated.trans (first : Iterated E p) (last : Iterated D q) : Iterated E (p.comp q) := by
  induction last with
  | start => exact first
  | next _ step ih => exact ih.next step

theorem Iterated.passive (h : Iterated E p) : p.Passive := by
  induction h with
  | start => exact identity_passive _
  | @next _ _ p q _ _ _ step ih => exact p.comp_passive q ih step.2.1

/-- Each prefix comparison is made on its own independent
product, including all newly inserted coordinates. The maps of
later equations enter only after this comparison.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,653–673`. -/
theorem Iterated.readings (h : Iterated E p) (ok : E.NoCut) :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, p.AtPoint y := by
  induction h with
  | start => exact (identity E).source_readings (identity_sameStage _) ok ok
  | @next _ _ p q _ _ prev step ih =>
    exact p.comp_readings q step.1 (prev.noCut ok) (step.noCut (prev.noCut ok)) ih

#print axioms comp_position
#print axioms comp_fresh
#print axioms Chronological.iterated
#print axioms Iterated.trans
#print axioms Iterated.passive
#print axioms Iterated.readings

end Hilbert16.CleanRoom.ScheduledPreparedRetention

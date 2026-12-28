import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
/-! # Storing a formula whose values are bounded near the base -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- With the formula closure on the chart, a well-formed formula whose
actual values are bounded near the base along the free inputs of the
regime is formed, positive by the real-bound criterion, and storable.
Source: `04-calculus.tex:561–615`, `05-elimination.tex:319–328`. -/
theorem formed_of_bounded
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    (g : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B g)
    (bounded : PacketFormula.BoundedNear B.point c (H.value g)) :
    ∃ (ok : (H.packet g).isSome) (pos : ((H.packet g).get ok).Positive),
      Stage.canStore Y B g ok := by
  obtain ⟨ok, result, storable⟩ := closure g adm
  have pos : ((H.packet g).get ok).Positive := result.2.2.2 bounded
  exact ⟨ok, pos, (storable pos).1⟩

/-- Storing such a formula after a segment keeps every change admissible. -/
theorem bounded_store_valid
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {X I : Endpoint source} (V : Segment X I H.endpoint)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    (g : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B g)
    (bounded : PacketFormula.BoundedNear B.point c (H.value g)) :
    ∃ (ok : (H.packet g).isSome) (pos : ((H.packet g).get ok).Positive)
      (stored : Stage.canStore Y B g ok),
      ∀ (j : ℕ) (c : Change I.m I.k),
        (V.extend (H.storeSegment g adm ok pos stored)).changes[j]? = some c →
          (V.extend (H.storeSegment g adm ok pos stored)).validChange j c := by
  obtain ⟨ok, pos, stored⟩ := H.formed_of_bounded closure g adm bounded
  exact ⟨ok, pos, stored,
    Segment.extend_valid V _ valid (H.storeSegment_structural g adm ok pos stored)⟩

/-- Storing such a formula after an exact-hit segment keeps the exact hit. -/
theorem bounded_store_hits
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {X I : Endpoint source} (V : Segment X I H.endpoint) (hV : V.Hits)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    (g : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B g)
    (bounded : PacketFormula.BoundedNear B.point c (H.value g)) :
    ∃ (ok : (H.packet g).isSome) (pos : ((H.packet g).get ok).Positive)
      (stored : Stage.canStore Y B g ok),
      (V.extend (H.storeSegment g adm ok pos stored)).Hits ∧
      ∀ (j : ℕ) (c : Change I.m I.k),
        (V.extend (H.storeSegment g adm ok pos stored)).changes[j]? = some c →
          (V.extend (H.storeSegment g adm ok pos stored)).validChange j c := by
  obtain ⟨ok, pos, stored⟩ := H.formed_of_bounded closure g adm bounded
  exact ⟨ok, pos, stored, H.extend_store g adm ok pos stored V hV valid⟩

#print axioms formed_of_bounded
#print axioms bounded_store_valid
#print axioms bounded_store_hits

end Hilbert16.CleanRoom.StageHistory

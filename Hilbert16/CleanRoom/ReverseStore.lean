import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReversePositive
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
/-! # Storing a reverse Taylor polynomial after an exact hit -/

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

/-- With the formula closure on this chart, the reverse Taylor polynomial
of a positive calculated scalar in an ordinary coordinate is formed,
positive and storable, and storing it after an exact-hit segment keeps the
exact hit and the admissibility of every change.
Source: `05-elimination.tex:254–281,319–328`, `04-calculus.tex:561–615`. -/
theorem extend_reverse_store
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {X I : Endpoint source} (V : Segment X I H.endpoint) (hV : V.Hits)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    (f : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive) (w : Fin N) (J : ℕ) :
    ∃ (adm' : Stage.wellFormed Y B (f.reverseTaylor w J))
      (ok' : (H.packet (f.reverseTaylor w J)).isSome)
      (pos' : ((H.packet (f.reverseTaylor w J)).get ok').Positive)
      (stored' : Stage.canStore Y B (f.reverseTaylor w J) ok'),
      (V.extend (H.storeSegment _ adm' ok' pos' stored')).Hits ∧
      ∀ (j : ℕ) (c : Change I.m I.k),
        (V.extend (H.storeSegment _ adm' ok' pos' stored')).changes[j]? = some c →
          (V.extend (H.storeSegment _ adm' ok' pos' stored')).validChange j c := by
  have adm' : Stage.wellFormed Y B (f.reverseTaylor w J) :=
    PacketFormula.admissible_reverseTaylor f w adm J
  obtain ⟨ok', _, storable⟩ := closure _ adm'
  have pos' := H.reverse_positive f ok pos w J ok'
  obtain ⟨stored', _⟩ := storable pos'
  exact ⟨adm', ok', pos', stored', H.extend_store _ adm' ok' pos' stored' V hV valid⟩

#print axioms extend_reverse_store

end Hilbert16.CleanRoom.StageHistory

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.RestrictionSection
/-! # The restriction step at a centered endpoint -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem exact_section_of_last_zero (Y : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source) {a : ℕ}
    (dim : Y.n = a+1) (base : Y.b = 0)
    (zeros : ∀ q, Y.anchors.point q (Fin.castAdd Y.k (Fin.cast dim.symm (Fin.last a))) = 0) :
    ∃ (J : Endpoint source) (C : Segment Y Y J),
      C.Plain ∧ C.Hits ∧ C.changes = [.restrict a] ∧ J.n = a := by
  rcases Y with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change N = a+1 at dim
  subst N
  change c = 0 at base
  subst c
  exact H.exact_section calculus zeros

#print axioms exact_section_of_last_zero

end Hilbert16.CleanRoom.Endpoint

import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.BranchCenter
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.BoundedDomain
import Mathlib.Data.Fin.Tuple.Embedding
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.SchurBlockInverse
/-! # The initial chart after two retained retests

Coalesce the initial reference selections on the matched primitive,
then replay the same finite recipe on the new common clock.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {q : Retention D J}

private theorem step.select_right {i : Instruction} (h : p.step .select i) : i = .select := by
  rcases h with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨_,ok⟩ | ⟨bad,_⟩ <;> try cases bad
  exact ok

end Hilbert16.CleanRoom.Retention

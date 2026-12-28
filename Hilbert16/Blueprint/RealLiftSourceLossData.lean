import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftMechanismIndices
import Hilbert16.Blueprint.Pending.RealLiftNamedFormulas
import Hilbert16.Blueprint.Pending.RealLiftRequestedSources
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.RealLiftFormulaCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Fixed numerical source data under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep the actual member, atom, derivative word, direction and source index.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
def PacketSourceIndex.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (B.reselectRealLift C L hL)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom.toOriginalRealLift C L hL
  requested := (requestedSourceObject_toOriginalRealLift C L hL R s.sign s.band s.atom).mpr s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- Copy the chosen normalizations, join weight and reserve before every
numerical loss level. The source index retains its original precision and cost.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,147–158,407–489. -/
def FixedSourceLossData.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (D : FixedSourceLossData A E U) :
    FixedSourceLossData A (fun i => (E i).reselectRealLift C L hL)
      (U.reselectRealLift C L hL) where
  normalization := fun i sign r hr => ((D.normalization i sign r hr).reselectRealLift C L hL).withFormula
    ((packetFormula_reselect_named C L hL).1 sign r.band r.exponent)
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s j hs => D.join_precision_room (s.toOriginalRealLift C L hL) j
    ((sourceMechanism_reselect_indices C L hL (s.toOriginalRealLift C L hL).term.mechanism).2.symm.trans hs)

end Hilbert16.Blueprint

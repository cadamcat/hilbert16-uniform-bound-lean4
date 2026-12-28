import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Literal request-level growth certificates under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep each of the four original growth inequalities with the same threshold.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
def PacketLabelGrowthAt.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {H : RateThreshold m} {K : ℝ}
    (P : PacketLabelGrowthAt A E Q H K) :
    PacketLabelGrowthAt A (fun i => (E i).reselectRealLift C L hL) Q H K where
  raw_growth := P.raw_growth
  side_growth := P.side_growth
  background_raw_growth := P.background_raw_growth
  background_raw_side := P.background_raw_side

/-- Retain the original threshold witness, expressions and growth certificate.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
def PacketLabelGrowth.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ} (P : PacketLabelGrowth A E Q K) :
    PacketLabelGrowth A (fun i => (E i).reselectRealLift C L hL) Q K :=
  P.imp (fun _ h => ⟨h.1, h.2.reselectRealLift C L hL⟩)

end Hilbert16.Blueprint

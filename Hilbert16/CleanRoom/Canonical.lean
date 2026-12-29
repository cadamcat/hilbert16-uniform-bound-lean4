import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Root
/-! # The initial scalar for the quantitative assertions -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Index the quantitative families by the same prepared starting
scalar as the first operation. This fixes a single library, chart,
datum and path supply for the entire family before any accuracy is
requested. The cores and the actual values are unchanged.
Source: `04-calculus.tex:34–39,223–241`, `05-elimination.tex:48–58,653–673`. -/
theorem RootCertificate.prepared (source : RootCertificate P A) :
    RootCertificate (prepareUniform P source.1.uniform) A := by
  obtain ⟨C,s,flag,mono,eq,frame,r,f,γ,w,real,values,tests⟩ := source.2
  exact ⟨⟨source.1.forward,source.1.uniform⟩,C,s,
    ⟨flag.domain,flag.scales,flag.backgrounds,flag.covered⟩,mono,eq,frame,r,f,γ,w,real,values,tests⟩

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
/-! # The old sheet determinations of a band atlas -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag Lift ι : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {sign : Bool} {band : Fin m} {point : ι → ComplexSpace (n + k)}
  (sheets : ∀ i, TestedSheet P sign band (point i)) (mark : ι → Lift)

/-- Each representative of an assembled band atlas reads its old equation
germ on the given primitive determination, with the original tag in the
first band. Source: `04-calculus.tex:915–939,998–1004`. -/
theorem coherentBandAtlas_sheetAt (agree : ∀ i j, mark i = mark j →
      ∀ y ∈ (sheets i).domain ∩ (sheets j).domain, (sheets i).graph =ᶠ[𝓝 y] (sheets j).graph)
    (erase : Lift → Tag)
    (primitive : ∀ i, system.context.primitiveLift (sheets i).lift = system.context.primitiveLift (erase (mark i)))
    (first : ∀ i, band = system.context.firstBand → (sheets i).lift = erase (mark i))
    (i : ι) (y : ComplexSpace (n + k)) (hy : y ∈ (coherentBandAtlas sheets mark agree).domain i) :
    ∃ S : TestedSheet P sign band y,
      system.context.primitiveLift S.lift = system.context.primitiveLift (erase (mark i)) ∧
      (band = system.context.firstBand → S.lift = erase (mark i)) ∧
      S.graph =ᶠ[𝓝 y] (coherentBandAtlas sheets mark agree).value i := by
  let S : TestedSheet P sign band y := { sheets i with contains := hy }
  exact ⟨S, primitive i, first i, Filter.EventuallyEq.rfl⟩

#print axioms coherentBandAtlas_sheetAt

end Hilbert16.CleanRoom

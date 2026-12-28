import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphForwardCoverage
import Hilbert16.CleanRoom.Calculus.OriginalContractedSheet
/-! # The band atlas of the original contracted sheets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag Lift ι : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {sign : Bool} {band : Fin m}
  {point : ι → ComplexSpace (n + k)} (sheets : ∀ i, TestedSheet P sign band (point i))
  (mark : ι → Lift)

/-- The locally tested graphs on each retained determination give its
lifted band atlas. Agreement is the germ agreement obtained by the
common broad comparison on intersections.
Source: `04-calculus.tex:915–939,998–1004`. -/
def coherentBandAtlas (agree : ∀ i j, mark i = mark j → ∀ y ∈ (sheets i).domain ∩ (sheets j).domain,
      (sheets i).graph =ᶠ[𝓝 y] (sheets j).graph) : LiftedVectorFunction Lift (n + k) q where
  Representative := ι
  tag := mark
  domain i := (sheets i).domain
  domain_open i := (sheets i).domain_open
  value i := (sheets i).graph
  smooth i := (sheets i).graph_smooth
  overlap i j same y hy := (agree i j same y hy).self_of_nhds

/-- Any point of one representative still has the same local tested
sheet and original mark. Source: `04-calculus.tex:915–939,998–1004`. -/
theorem coherentBandAtlas_sheet (agree) (erase : Lift → Tag)
    (oldMark : ∀ i, erase (mark i) = (sheets i).lift)
    (i : ι) (y : ComplexSpace (n + k)) (hy : y ∈ (coherentBandAtlas sheets mark agree).domain i) :
    ∃ S : TestedSheet P sign band y,
      S.lift = erase ((coherentBandAtlas sheets mark agree).tag i) ∧
      S.graph =ᶠ[𝓝 y] (coherentBandAtlas sheets mark agree).value i := by
  let S : TestedSheet P sign band y := { sheets i with contains := hy }
  exact ⟨S, (oldMark i).symm, Filter.EventuallyEq.rfl⟩

#print axioms coherentBandAtlas
#print axioms coherentBandAtlas_sheet

end Hilbert16.CleanRoom

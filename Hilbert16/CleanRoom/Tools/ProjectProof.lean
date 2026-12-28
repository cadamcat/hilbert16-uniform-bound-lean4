import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ProjectAxis
import Hilbert16.CleanRoom.Tools.ProjectCenter
import Hilbert16.CleanRoom.Tools.ProjectCenterSum
import Hilbert16.CleanRoom.Tools.ProjectFloor
import Hilbert16.CleanRoom.Tools.ProjectSection
import Hilbert16.CleanRoom.Tools.ProjectSelection
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The center construction selects a common numerical alternative for
the incoming transverse coordinate and the actual stored even sum. -/
theorem project_with_calculus {source : RootCertificate P A}
    (calculus : Packages.FormulaPacketClosure source) (X : Endpoint source)
    (i : Fin (X.d+1)) (r : ℕ) (mode : Mode) (high : 1 < r)
    (act : active X i mode r) (no : ¬ restrictible X i r mode) :
    Reached source fun Z => ∃ j l s w θ, centerCall X i r mode Z j l s w θ := by
  obtain ⟨Tag,m,k,n,d,F,b,Y,B,H,z,direction,center⟩ :=
    normalized_axis_exists calculus X i r (by omega) act.2.2.1
  obtain ⟨Tag',m',k',n',d',F',b',Y',B',H',j,L,s,w,raw⟩ :=
    project_center_from_axis calculus X H.endpoint i r z high direction center
  let Z := H'.endpoint
  have nonzero (eq : mode = .zeros) : ∀ᶠ a in atTop, w a ≠ 0 := by
    exact raw.transverse_nonzero (eq ▸ no)
  obtain ⟨t,ht,θ,pick,alternative⟩ :=
    choose_project_floor mode raw.2.1 raw.2.2.2.2.2.1 (Z.samples j) nonzero
  apply (Z.select t ht).reached
  exact ⟨j,L,s ∘ t,w ∘ t,θ,raw.select t ht,pick,alternative⟩

theorem project (origin : RootCertificate P A) : Project origin := by
  intro given
  exact project_with_calculus given.1

#print axioms project_with_calculus
#print axioms project

end Hilbert16.CleanRoom.InductionCases

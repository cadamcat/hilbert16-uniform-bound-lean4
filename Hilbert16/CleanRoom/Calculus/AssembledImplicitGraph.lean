import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BandSheetAtlas
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.RealGraphSource
import Hilbert16.CleanRoom.Calculus.TerminalImplicitAtlas
/-! # The lifted graph assembled from the continued band sheets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag Lift : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
  {Index : Bool → Fin m → Type}
  {point : ∀ sign band, Index sign band → ComplexSpace (n + k)}
  (sheets : ∀ sign band i, TestedSheet P sign band (point sign band i))
  (mark : ∀ sign band, Index sign band → Lift)
  (agree : ∀ sign band i j, mark sign band i = mark sign band j →
    ∀ y ∈ (sheets sign band i).domain ∩ (sheets sign band j).domain,
      (sheets sign band i).graph =ᶠ[𝓝 y] (sheets sign band j).graph)

/-- Coherent continued sheets, with the actual real chart in both first
bands, give the lifted implicit graph over a given product room of the real
branch. The real source and terminal atlas are computed from the actual real
branch and its regular limiting equation.
Source: `04-calculus.tex:223–241,675–687,915–939,998–1004`. -/
def liftedImplicitGraphFromSheets (L : OrdinaryImplicitLimit P) (products : GraphProductRoom R L.realDomain)
    (erase : Lift → Tag) (keep : Tag → Lift) (eraseKeep : Function.LeftInverse erase keep)
    (primitive : ∀ sign band i,
      S.context.primitiveLift (sheets sign band i).lift = S.context.primitiveLift (erase (mark sign band i)))
    (first : ∀ sign i, (sheets sign S.context.firstBand i).lift = erase (mark sign S.context.firstBand i))
    (central : LiftedVectorFunction Lift (n + k) q)
    (holomorphic : ∀ r, AnalyticOnNhd ℂ (central.value r) (central.domain r))
    (included : ∀ sign, LocalLiftedVectorInclusion
      (coherentBandAtlas (sheets sign S.context.firstBand) (mark sign S.context.firstBand) (agree sign S.context.firstBand))
      central)
    (atReal : ∀ sign (y : Space (n + k)), packetOrdinaryInput y ∈ products.ordinary → packetFreeInput y ∈ products.free →
      ∃ rep : VectorRepresentativeAt
        (coherentBandAtlas (sheets sign S.context.firstBand) (mark sign S.context.firstBand) (agree sign S.context.firstBand))
        (keep (S.context.realLift (realOrdinaryGraphInput y (B.value y)))) (complexify y),
        rep.value = complexify (B.value y)) : LiftedImplicitGraph S R B := by
  let realMark := fun y => keep (S.context.realLift (realOrdinaryGraphInput y (B.value y)))
  let depth (sign : Bool) : Fin (m + 1) → LiftedVectorFunction Lift (n + k) q :=
    Fin.lastCases (terminalImplicitAtlas Lift L)
      (fun band => coherentBandAtlas (sheets sign band) (mark sign band) (agree sign band))
  have lastDepth (sign : Bool) : depth sign (Fin.last m) = terminalImplicitAtlas Lift L :=
    Fin.lastCases_last
  have bandDepth (sign : Bool) (band : Fin m) : depth sign band.castSucc =
      coherentBandAtlas (sheets sign band) (mark sign band) (agree sign band) := Fin.lastCases_castSucc _
  refine {
    Lift := Lift
    erase := erase
    ordinary := L
    central := central
    central_holomorphic := holomorphic
    atDepth := depth
    firstToCentral := fun sign => ?_
    retained := fun sign j => ?_
    sheet := fun sign j => ?_
    terminal_room := fun sign => ?_
    terminal_value := fun sign => ?_
    ordinaryDomain := products.ordinary
    ordinary_open := products.ordinary_open
    ordinary_contains := products.contains
    ordinary_inside := products.inside
    freeDomain := products.free
    free_open := products.free_open
    source_room := products.source
    realLift := realMark
    realLift_fixed := ?_
    real_lift := fun y _ _ => eraseKeep _
    real_central := ?_
    realFirstBand := ?_
    cofinal := products.cofinal }
  · rw [bandDepth]
    exact included sign
  · refine Fin.lastCases ?_ (fun band => ?_) j
    · rw [lastDepth]
      intro r x y _ _ ordinary _
      exact congrArg (fun t : ComplexSpace n => fun i => L.complexInput t (Fin.natAdd n i)) (funext ordinary)
    · rw [bandDepth]
      intro r x y hx hy ordinary free
      exact (sheets sign band r).retained_independence x y hx hy ordinary free
  · rw [bandDepth]
    exact coherentBandAtlas_sheetAt (sheets sign j) (mark sign j) (agree sign j) erase
      (primitive sign j) (fun i same => by subst j; exact first sign i)
  · rw [lastDepth]
    exact fun r y hy => (terminalImplicitAtlas_domain Lift L r y).mp hy
  · rw [lastDepth]
    exact fun r y _ => terminalImplicitAtlas_value Lift L r y
  · intro y hy hw
    obtain ⟨V, openV, hit, _, constant⟩ := realBranch_oldLift_locally_fixed R B (products.source y hy hw)
    exact ⟨V, openV, hit, fun z hz => congrArg keep (constant z hz)⟩
  · intro y hy hw
    obtain ⟨r, hr⟩ := atReal false y hy hw
    obtain ⟨t, same⟩ := (included false).sample r
    exact ⟨t, same.1.symm.trans hr⟩
  · intro sign y hy hw
    rw [bandDepth]
    exact atReal sign y hy hw

#print axioms liftedImplicitGraphFromSheets

end Hilbert16.CleanRoom

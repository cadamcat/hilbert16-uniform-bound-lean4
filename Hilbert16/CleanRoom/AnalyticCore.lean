import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAtlas
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticRealLifts
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The real and complex scalar of the analytic tuple -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

/-- The output retains the context and every input in the
primitive determinations and the indexed cutoff functions.
Ordinary source dependencies for the finite demands can now
be computed on this atlas.
Source: `04-calculus.tex:95–109,197–209,223–241,623–652`. -/
def analyticScalar (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) :
    PacketCore Tag G N c :=
  let Z := H.analyticTuple ok adm laws
  let C := H.analyticContext ok adm
  { C with
    toPacketAtlas := H.analyticAtlas ok adm laws
    PrimitiveLift := C.PrimitiveLift × ((i : Fin s) → (Z.core i).PrimitiveLift)
    primitiveLift t := (C.primitiveLift t,fun i => (Z.core i).primitiveLift t)
    realCentral := H.centralAtReal ok adm
    realRawRoot := by
      intro sign x hx
      change Nonempty (RepresentativeAt (H.analyticRaw ok adm laws sign (PacketLabel.root M))
        ((Y 0).core.realLift x) _)
      rw [H.analyticRaw_root ok adm laws sign]
      exact H.analyticRoot_real ok adm x hx sign
    realFunction := H.analyticReal (f := f) ok
    realFunction_analytic := H.analyticReal_analytic ok adm
    realFunction_identity := H.centralAtReal_value ok adm
    Cutoff := C.Cutoff ⊕ (Σ i : Fin s, (Z.core i).Cutoff)
    cutoff := Sum.elim C.cutoff (fun v => (Z.core v.1).cutoff v.2)
    cutoff_real := Sum.rec (fun v => C.cutoff_real v)
      (fun v => (Z.core v.1).cutoff_real v.2) }

theorem analyticScalar_restriction :
    PacketRestriction (Y 0).core (H.analyticScalar ok adm laws) := by
  have cut := H.context_restriction ok adm
  exact ⟨rfl,rfl,rfl,rfl,cut.real_subset,cut.cofinal⟩

theorem analyticScalar_value (x : Space (N+K))
    (hx : x ∈ (H.analyticScalar ok adm laws).realDomain) :
    (H.analyticScalar ok adm laws).realFunction x = (H.value (.analytic s f U fs) x : ℂ) :=
  (H.analytic_values ok adm x hx).2.symm

#print axioms analyticScalar
#print axioms analyticScalar_restriction
#print axioms analyticScalar_value

end Hilbert16.CleanRoom.RawStack

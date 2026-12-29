import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
/-!
# Actual current scales on an implicit graph

The first graph germ agrees with the original real implicit root at the
selected determination. Graph-pulled logarithms therefore recover the old
current scales at the actual reconstructed input.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

variable {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis} {G : LiftedImplicitGraph S R B}
  {A : ImplicitTailAtlases L G}

/-- Equal selected logarithm atlases and lifts identify actual real scales
on a common domain, even when their scalar expression packets differ. -/
theorem realScaleFunction_eq_of_shared_logarithms {Tag' : Type} {m' n' k' : ℕ}
    {F' : FlagSignature m' k'} {b' : Space n'} (C D : PacketCore Tag' F' n' b')
    (hlog : D.logarithm = C.logarithm) (hband : D.firstBand = C.firstBand)
    (hlift : D.realLift = C.realLift) {y : Space (n' + k')}
    (hC : y ∈ C.realDomain) (hD : y ∈ D.realDomain) :
    D.realScaleFunction y = C.realScaleFunction y := by
  funext i
  rw [D.realScale_identity y hD i, C.realScale_identity y hC i]
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.logarithm true C.firstBand i) (C.realLift y)
      (fun j => (y j : ℂ)), s.value = (D.realLogarithm y hD i).value := by
    rw [← hlog, ← hband, ← hlift]
    exact ⟨D.realLogarithm y hD i, rfl⟩
  have heq : s.value = (C.realLogarithm y hC i).value :=
    (C.logarithm true C.firstBand i).overlap s.representative
      (C.realLogarithm y hC i).representative
      (s.same_lift.trans (C.realLogarithm y hC i).same_lift.symm)
      ⟨s.contains, (C.realLogarithm y hC i).contains⟩
  rw [← hs, heq]

end Hilbert16.EliminationCharts

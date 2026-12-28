import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteNestedRootArrays
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetestStart
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal arrays of two nested tests of a scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {T V W : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {D : FlagSaturation S.flag}

/-- The two tests of the original scalar determine their relative
terminal arrays at the retained exponents and ordinary coordinates.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–239`. -/
theorem prepared_nested_terminal_germs
    {K : PacketAtlas V S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {L : PacketAtlas W D.signature D.ordinaryCount D.flag.ordinaryLimit}
    (old : Refinement.Terminal S P.core.toPacketAtlas K)
    (new : Refinement.Terminal (prepared_compose_saturation S D) P.core.toPacketAtlas L) :
    let projection := coordinateSelector (𝕜 := ℝ) D.retainedOrdinary
    let pull := ComplexOrdinaryGerm.pullback projection (projection.analyticAt _)
      (prepared_saturation_ordinary_limit S D)
    (∀ sign μ, (L.tree.array sign).coeff (raiseExponent D.oldNode μ) = pull ((K.tree.array sign).coeff μ)) ∧
      ∀ sign ν, ν ∉ range (raiseExponent D.oldNode) → (L.tree.array sign).coeff ν = 0 := by
  let U := prepared_compose_saturation S D
  let projection := coordinateSelector (𝕜 := ℝ) D.retainedOrdinary
  let pull := ComplexOrdinaryGerm.pullback projection (projection.analyticAt _)
    (prepared_saturation_ordinary_limit S D)
  let pullOld := ComplexOrdinaryGerm.pullback (Refinement.ordinary S) ((Refinement.ordinary S).analyticAt _)
    (funext (prepared_retest_ordinary_limit S))
  let pullNew := ComplexOrdinaryGerm.pullback (Refinement.ordinary U) ((Refinement.ordinary U).analyticAt _)
    (funext (prepared_retest_ordinary_limit U))
  have readOld := prepared_retest_terminal_germs S _ _ old
  have readNew := prepared_retest_terminal_germs U _ _ new
  have exponent (ν : Retest.FlagExponent m) :
      raiseExponent D.oldNode (raiseExponent S.oldNode ν) = raiseExponent U.oldNode ν :=
    PreparedRetention.raiseExponent_of_composed_nodes S.oldNode D.oldNode U.oldNode (fun _ => rfl) ν
  have compose (g : ComplexOrdinaryGerm b) : pullNew g = pull (pullOld g) := by
    change ComplexOrdinaryGerm.pullback (Refinement.ordinary U) _ _ g =
      ComplexOrdinaryGerm.pullback projection _ _
        (ComplexOrdinaryGerm.pullback (Refinement.ordinary S) _ _ g)
    rw [← ComplexOrdinaryGerm.ofFun_representative g]
    simp only [ComplexOrdinaryGerm.pullback_ofFun]
    rfl
  change (∀ sign μ, (L.tree.array sign).coeff (raiseExponent D.oldNode μ) = pull ((K.tree.array sign).coeff μ)) ∧ _
  constructor
  · intro sign μ
    by_cases inOld : μ ∈ range (raiseExponent S.oldNode)
    · obtain ⟨ν, rfl⟩ := inOld
      rw [exponent, readOld.1, readNew.1]
      exact compose _
    · have outside : raiseExponent D.oldNode μ ∉ range (raiseExponent U.oldNode) := by
        rintro ⟨ν, point⟩
        exact inOld ⟨ν, (raiseExponent_strictMono D.oldNode).injective ((exponent ν).trans point)⟩
      exact (readNew.2 sign _ outside).trans
        (((congrArg pull (readOld.2 sign μ inOld)).trans (map_zero pull)).symm)
  · intro sign ν outside
    have notRoot : ν ∉ range (raiseExponent U.oldNode) := by
      rintro ⟨μ, h⟩
      exact outside ⟨raiseExponent S.oldNode μ, (exponent μ).trans h⟩
    exact readNew.2 sign ν notRoot

#print axioms prepared_nested_terminal_germs

end Hilbert16.CleanRoom.Route

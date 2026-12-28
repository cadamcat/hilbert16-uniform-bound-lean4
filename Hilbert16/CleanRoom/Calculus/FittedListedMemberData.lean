import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # The finite operands of a fitted solved list

The equation indices and the ordinary context operand come from the old list.
Its restrictions preserve the equation atlases, and the graph uses one real
mark on its first band. Source: `04-calculus.tex:95–109,223–241,943–1016`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The actual list indices of the equations retain their original atlases.
The context operand is the product recut of the original context. -/
theorem exists_listedMemberOperands
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (inhabited : ∀ e, ((raw e).core.realDomain).Nonempty) :
    ∃ (indices : Fin q → Fin v) (ctx : Fin v) (D : ProductRoom S.context),
      (∀ r, (raw (indices r)).core.toPacketAtlas = (P.equation r).toPacketAtlas) ∧ (raw ctx).core = D.core := by
  choose indices inside eqn using equations
  obtain ⟨ctx, h, same⟩ := context
  let K := (raw ctx).core
  obtain ⟨x, hx⟩ := inhabited ctx
  let f : Space k := fun l => x (Fin.natAdd (n + q) l)
  have fIn : f ∈ K.freeDomain := ((K.real_domain_product x).mp hx).2
  have insideProduct (y : Space (n + q)) (z : Space k)
      (hy : y ∈ K.ordinaryDomain) (hz : z ∈ K.freeDomain) :
      Fin.append y z ∈ S.context.realDomain := h.2.2.2 (by
    simpa only [productSet, mem_ofPred_eq, Fin.append_left, Fin.append_right] using And.intro hy hz)
  let D : ProductRoom S.context := {
    ordinary := K.ordinaryDomain
    ordinary_open := h.1
    ordinary_contains := h.2.1
    ordinary_subset := fun y hy => by
      simpa only [Fin.append_left] using ((S.context.real_domain_product _).mp (insideProduct y f hy fIn)).1
    free := K.freeDomain
    free_open := h.2.2.1
    free_subset := fun z hz => by
      simpa only [Fin.append_right] using
        ((S.context.real_domain_product _).mp (insideProduct (Fin.append b u) z h.2.1 hz)).2 }
  refine ⟨indices, ctx, D, ?_, same⟩
  intro r
  rw [eqn r]
  rfl

/-- The selected frame's cofinal real room reaches the real domain of
every member of its actual old list. -/
theorem listedMember_realNonempty [NeZero v]
    (G : SheetGraph Xw L weight) {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {near : Set (ComplexSpace (n + q))} {order : ℕ}
    (cut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict cut) near order fun e => (raw e).core) :
    ∀ e, ((raw e).core.realDomain).Nonempty := by
  obtain ⟨t, h⟩ := ((frameCutRoom_spec G cut).2.2.2.2.2 S.contextData.regime).exists
  obtain ⟨s, Y, index, same, inside, _⟩ := listed
  intro e
  have reads := (frameCutRoom_spec G cut).2.2.2.1 _ h
  have included := inside (index e) reads
  rw [same e] at included
  exact ⟨_, included⟩

/-- All path determinations of the selected solve agree on the first band. -/
theorem sheetGraph_firstPathMarks (G : SheetGraph Xw L weight)
    (φ : ℂ → Fin k → ℂ) (sign sign' : Bool) (j : Fin m) (first : j.val = 0) :
    (pathMark G.old S.context.firstBand φ sign j : G.graph.Lift) =
      pathMark G.old S.context.firstBand φ sign' j := by
  obtain ⟨p, hp⟩ := (saturated_farFree S.contextData.regime.flag_saturated G.level).exists
  have point : Fin.append b (fun l => S.contextData.regime.flag.scale p (F.freeNode l)) ∈
      productSet G.box (farFree F G.level) := by
    simpa only [productSet, mem_ofPred_eq, Fin.append_left, Fin.append_right] using And.intro G.box_contains hp
  have band : j = S.context.firstBand := Fin.ext (first.trans S.context.firstBand_zero.symm)
  subst j
  simp only [pathMark, G.first_tag point φ sign, G.first_tag point φ sign']

#print axioms exists_listedMemberOperands
#print axioms listedMember_realNonempty
#print axioms sheetGraph_firstPathMarks

end Hilbert16.CleanRoom.Series

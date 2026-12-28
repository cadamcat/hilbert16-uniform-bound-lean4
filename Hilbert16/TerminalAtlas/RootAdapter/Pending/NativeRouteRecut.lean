import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.CleanRoom.Calculus.FarTails
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.MatchedRoomsRecut
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ListedNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRouteStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
/-! # The common initial room of the recorded native recipe

The old scalar and its native operands keep their finite recipe on
the intersection of their admissible real rooms. Both free rooms keep
the tails of the target sequences, so the smaller primitive occurrences
retain the original tables. Source: `03-separation.tex:91–112`,
`04-calculus.tex:46–77,95–127,1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open Joint JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A recut of a native occurrence keeps the original chart packet
and the original table. -/
theorem _root_.Hilbert16.CleanRoom.Joint.PrimitiveOccurrence.Realizes.recut
    {a : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {input : PrimitiveFlagMap model C}
    {ω : List (Fin a)} {w : PrimitiveOccurrence model input ω}
    {Q : PacketCore (FlagLift F) F n b} (realizes : w.Realizes Q)
    {O : Set (Space n)} {W : Set (Space k)} (inside : Inside Q O W)
    (tail : PrimitiveTable.CutFreeTails w.packet.core W) :
    ∃ next : PrimitiveOccurrence model input ω, next.table = w.table ∧ next.Realizes (Hilbert16.CleanRoom.recut Q O W inside) := by
  obtain ⟨valid, array, _, same, uniform⟩ := realizes
  have exactCore := eq_of_heq same
  let cut : Inside (Hilbert16.CleanRoom.recut w.packet.core w.cutOrdinary w.cutFree w.inside) O W := exactCore ▸ inside
  let next : PrimitiveOccurrence model input ω :=
    { w with cutOrdinary := O, cutFree := W, inside := w.inside.of_recut cut }
  have packet : Hilbert16.CleanRoom.recut Q O W inside = Hilbert16.CleanRoom.recut next.packet.core next.cutOrdinary next.cutFree next.inside :=
    (recut_congr exactCore inside).trans (recut_recut_eq w.inside cut)
  exact ⟨next, rfl, valid, array, tail, heq_of_eq packet, uniform⟩

variable {v r : ℕ} {L : PacketCore (FlagLift F) F n b}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}

/-- The fixed native members of the original chart give a recorded
start for the actual recipe, on the common recut of the chart and the
stored scalar. -/
theorem nativeRouteStart_on_commonFrame
    (positive : P.Positive) (laws : UniformRootLaws P.core)
    (flag : FieldFlagIdentity P C) (index : ℕ → ℕ) (strict : StrictMono index)
    (points : ∀ q, A.point q = C.reference (index q))
    (frame : RootFrame C L) (forward : RootForwardFreeRoom L)
    (real : ∀ x ∈ L.realDomain, (L.realFunction x).im = 0)
    (atlas : L.backgroundAtlas = P.core.backgroundAtlas)
    (background : L.background = P.core.background) (logs : L.logarithm = P.core.logarithm)
    (lift : L.realLift = P.core.realLift)
    (T : Fin v → FrameAtom L) (law : ListedLaw L T) (room : ∀ i, L.realDomain ⊆ (T i).core.realDomain)
    (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (slots : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      ∃ i, (T i).core = (primitiveLeaf _ P.core w j).core)
    (replay : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf _ P.core w j).occurrence) :
    HasRecordedStart P A := by
  let O := L.ordinaryDomain ∩ P.core.ordinaryDomain
  let W := L.freeDomain ∩ P.core.freeDomain
  have openO : IsOpen O := L.ordinaryDomain_open.inter P.core.ordinaryDomain_open
  have center : b ∈ O := ⟨L.ordinary_contains, P.core.ordinary_contains⟩
  have openW : IsOpen W := L.freeDomain_open.inter P.core.freeDomain_open
  have insideL : Inside L O W := ⟨openO, center, openW, fun _ h => (L.real_domain_product _).2 ⟨h.1.1, h.2.1⟩⟩
  have insideP : Inside P.core O W :=
    ⟨openO, center, openW, fun _ h => (P.core.real_domain_product _).2 ⟨h.1.2, h.2.2⟩⟩
  have inside (i) : Inside (T i).core O W := ⟨openO, center, openW, insideL.2.2.2.trans (room i)⟩
  have hm : 0 < m := (Nat.zero_le _).trans_lt L.firstBand.isLt
  have far : FarPathFree F b W := FarPathFree.inter forward laws.forward
  let core := recut L O W insideL
  let members := fun i => recutAtom (T i) insideL (inside i)
  have oldCut := PrimitiveTable.CutFreeTails.restriction insideP (far.freeTails hm P.core)
  have cut : PacketRestriction P.core core :=
    ⟨atlas, background, logs, lift, insideP.2.2.2, oldCut.cofinal⟩
  obtain ⟨_, regime, _⟩ := packetRestriction_regime_tail_exists cut A (PacketRequest.nonempty m n k b).some
  have nonempty : W.Nonempty := ⟨packetFreeInput (regime.point 0), (regime.admissible 0).2⟩
  have listed : ListedLaw core members := law.recut insideL inside nonempty ⟨regime⟩
  have view := listed
  obtain ⟨_, _, _, _, _, _, context, isContext⟩ := view
  have uniform : UniformDatumLaw core := isContext ▸ (listed.jointLaw.uniform context)
  let K := RealPacketField.ofCore core uniform.choose (fun x hx => real x (insideL.2.2.2 hx))
  have baseCut := PrimitiveTable.CutFreeTails.restriction insideL (far.freeTails hm L)
  have selected : SelectedNativeMembers (K := K) members (RootExpression.assemble f γ) P.core w := by
    intro address
    let leaf := primitiveLeaf (RootExpression.assemble f γ) P.core w address
    have read : leaf.occurrence.Realizes leaf.core := (primitiveLeaf_reads _ _ w old address).1
    obtain ⟨i, same⟩ := slots address
    have realize : leaf.occurrence.Realizes (T i).core := same ▸ read
    obtain ⟨next, table, actual⟩ := realize.recut (inside i) (far.freeTails hm leaf.occurrence.packet.core)
    exact ⟨i, next, table, actual, Subset.rfl⟩
  exact nativeRouteStart (K := K) positive laws.uniform flag index strict points (frame.of_restriction baseCut)
    cut far members listed f γ w old value selected replay

#print axioms PrimitiveOccurrence.Realizes.recut
#print axioms nativeRouteStart_on_commonFrame

end Hilbert16.CleanRoom.Refinement

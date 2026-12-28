import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CommonPrimitiveScales
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Real comparisons of separately tested primitive charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : RealPacketField U G N c} {Z : RealPacketField V G N c}
  {B : PacketRegimeWitness Y.core} {D : PacketRegimeWitness Z.core}

namespace Origin

/-- At every admitted real point the primitive scalar is the
original scalar at its actual retained input. -/
theorem real_value (O : Origin source Y B) (x : Space (N+K)) (hx : x ∈ Y.core.realDomain) :
    Y.value x = P.value (O.input x) := by
  cases O with
  | initial _ _ => rfl
  | expanded _ S free _ ok =>
    change ((Refinement.core source S free ok).realFunction x).re = _
    rw [((Refinement.tested source S free ok).2.2.1 x hx).2.2.1]
    rfl

/-- The actual retained real background belongs to the same
original dependent or free level. -/
theorem real_background (O : Origin source Y B) (x : Space (N+K)) (hx : x ∈ Y.core.realDomain)
    (i : Fin m) :
    Y.core.realBackgroundFunction x (O.oldNode i) =
      P.core.realBackgroundFunction (O.input x) i := by
  cases O with
  | initial _ _ => rfl
  | expanded _ S free _ ok =>
    exact (((Refinement.tested source S free ok).2.2.1 x hx).2.2.2 i).2

/-- Two genuine primitive tests with the same original input map
and retained nodes have the same scalar and retained background
functions on common admitted real inputs. Agreement of the added
dependent rows then gives equality of the entire scale flag. -/
theorem common_real_of_added (O : Origin source Y B) (O' : Origin source Z D)
    (input : O.input = O'.input) (node : O.oldNode = O'.oldNode)
    {x : Space (N+K)} (hx : x ∈ Y.core.realDomain) (hy : x ∈ Z.core.realDomain)
    (added : ∀ i, i ∉ range O.oldNode → i ∉ range G.freeNode →
      Y.core.realBackgroundFunction x i = Z.core.realBackgroundFunction x i) :
    Y.value x = Z.value x ∧ Y.scale x = Z.scale x := by
  refine ⟨(O.real_value x hx).trans (by rw [input]; exact (O'.real_value x hy).symm),?_⟩
  rw [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy]
  apply common_scales_of_backgrounds hx hy
  intro i dep
  by_cases retained : i ∈ range O.oldNode
  · obtain ⟨j,rfl⟩ := retained
    exact (O.real_background x hx j).trans (by rw [input,node]; exact (O'.real_background x hy j).symm)
  · exact added i retained dep

/-- The primitive comparison holds along each regime if the
additional real background rows agree there. Only actual admitted
real values are used. -/
theorem common_along_of_added (O : Origin source Y B) (O' : Origin source Z D)
    (input : O.input = O'.input) (node : O.oldNode = O'.oldNode)
    (added : ∀ W : PacketRegimeWitness Z.core, ∀ᶠ a in atTop,
      W.point a ∈ Y.core.realDomain →
      ∀ i, i ∉ range O.oldNode → i ∉ range G.freeNode →
        Y.core.realBackgroundFunction (W.point a) i = Z.core.realBackgroundFunction (W.point a) i) :
    Stage.CommonAlong (fun _ : Fin 1 => Y) (fun _ : Fin 1 => Z) := by
  intro W
  filter_upwards [added W] with a compare hx
  obtain ⟨scalar,scale⟩ := O.common_real_of_added O' input node hx (W.admissible a) (compare hx)
  exact ⟨fun _ => scalar,scale⟩

#print axioms real_value
#print axioms real_background
#print axioms common_real_of_added
#print axioms common_along_of_added

end Origin
end Hilbert16.CleanRoom

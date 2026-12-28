import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamily
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
/-! # The old packet test at an interpolated comparison target -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {R : PacketRequest m n k b} {R' : PacketRequest m (n + q) k (Fin.append b u)}
  (T : PacketTest F n b R)
  {Q : OrdinaryInterpolationRequest (n + q) (Fin.append b u)} {S : OrdinaryInterpolationScheme Q}
  {ι : Type} {I : OrdinaryInterpolationFamilyInput S ι}
  (U : ControlledOrdinaryInterpolants I) (i : ι)

/-- One old target test uses the constructed ordinary interpolant with
the original free path and angular rooms cut at the requested backstep. The old request's
guards are paid before using the test. Source: `04-calculus.tex:695–855`. -/
def comparisonPacketTest
    (room : Q.room.larger ⊆ R'.ordinary.larger)
    (wide : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → |z.im| < Q.width)
    (order : R'.jetOrder + R'.taylorOrder ≤ T.geometry.jetOrder)
    (side : R'.minimumSideWeight ≤ T.geometry.sideWeight)
    (joins : ∀ j, T.geometry.epsilon j ≤ R'.maximumJoinEpsilon j)
    (after : T.path.anchor ≤ (I.datum i).anchor)
    (backstep : R'.backstep ≤ Q.backstep)
    (pathBack : T.path.start ≤ (I.datum i).anchor - R'.backstep)
    (roomBack : ∀ sign j, (T.geometry.room sign j).start < (I.datum i).anchor - R'.backstep) :
    PacketTest F (n + q) (Fin.append b u) R' where
  path := T.path
  ordinary := U.completeTest i R'.jetOrder
  workingAnchor := (I.datum i).anchor
  working_anchor_after_tuning := after
  geometry := T.geometry.restrictStart ((I.datum i).anchor - R'.backstep)
    ((T.geometry.common_start true T.path.smallestNode).symm.trans_le
      (roomBack true T.path.smallestNode).le)
  geometry_order := order
  side_weight_guard := side
  join_epsilon_guard := joins
  full_ordinary_range := by
    intro sign j z hz _
    have bound : T.geometry.commonStart ≤ (I.datum i).anchor - R'.backstep :=
      (T.geometry.common_start sign j).symm.trans_le (roomBack sign j).le
    have old := T.geometry.restrictStart_domain_subset _ bound hz
    refine ⟨?_, ?_⟩
    · change z ∈ (U.selected i).test.domain
      rw [(U.selected i).domain]
      exact wide sign j z old
    · exact room ((U.selected i).ordinary_range z (wide sign j z old))
  backstep_room := by
    change (U.selected i).test.start ≤ _
    rw [(U.selected i).start]
    exact sub_le_sub_left backstep _
  path_backstep := pathBack
  geometry_backstep := rfl

/-- The selected old test attains the full independent complex input
and the prescribed lower real jets at that same comparison sample.
Source: `04-calculus.tex:711–745,825–855,927–939`. -/
theorem comparisonPacketTest_reads
    (room : Q.room.larger ⊆ R'.ordinary.larger)
    (wide : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → |z.im| < Q.width)
    (order : R'.jetOrder + R'.taylorOrder ≤ T.geometry.jetOrder)
    (side : R'.minimumSideWeight ≤ T.geometry.sideWeight)
    (joins : ∀ j, T.geometry.epsilon j ≤ R'.maximumJoinEpsilon j)
    (after : T.path.anchor ≤ (I.datum i).anchor)
    (backstep : R'.backstep ≤ Q.backstep)
    (pathBack : T.path.start ≤ (I.datum i).anchor - R'.backstep)
    (roomBack : ∀ sign j, (T.geometry.room sign j).start < (I.datum i).anchor - R'.backstep) :
    let test := comparisonPacketTest T U i room wide order side joins after backstep pathBack roomBack
    let z := interpolationPoint (I.datum i)
    test.input z = Fin.append (I.datum i).target (fun j => Complex.exp (T.path.freeLog z j)) ∧
    ∀ a ≤ Q.lowerOrder, ∀ j,
      realJet a (fun t => (test.ordinary.real_reference t j : ℂ)) (I.datum i).anchor =
        ((I.datum i).jet a j : ℂ) := by
  refine ⟨?_, fun a ha j => (U.selected i).lower_jets a ha j⟩
  change Fin.append ((U.completeTest i R'.jetOrder).value (interpolationPoint (I.datum i)))
    (fun j => Complex.exp (T.path.freeLog (interpolationPoint (I.datum i)) j)) = _
  rw [U.completeTest_target]

#print axioms comparisonPacketTest_reads

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.EvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Generated affine evaluations with their full admitted base inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}

/-- Retain the full base evaluations used by an affine response, together with
the exact transported family and full evaluations. Admission refers to this
same base family. Source: 04-calculus.tex:93–122,185–241. -/
structure AffineRetainedEvaluation (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (rooms : DatumEvaluationRooms P.core P.data)
    (R : PacketRequest m n k c) (ι : Type)
    (out : ControlledPacketTests F c ((pullDatum b c L P).plan R).working ι)
    (E : ∀ i, PacketEvaluation (affineCore b c L P.core) (out.test i)) where
  family : ControlledPacketTests F b (P.data.plan (pushRequest b c L R)).working ι
  evaluation : ∀ i, PacketEvaluation P.core (family.test i)
  admitted : rooms.accepts (pushRequest b c L R) ι family evaluation
  output_family : out = pullControlled b c L family
  output_evaluation : HEq E (fun i => pullEvaluation b c L (evaluation i))

/-- The literal affine response supplies its actual full base response and,
when the base admits it, its admission before transporting the output. No
independently chosen inverse evaluation is required.
Source: 04-calculus.tex:93–122,185–241. -/
def affineResponseRetainedEvaluation (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (rooms : DatumEvaluationRooms P.core P.data)
    (R : PacketRequest m n k c) (ι : Type)
    (out : ControlledPacketTests F c ((pullDatum b c L P).plan R).working ι)
    (h : out.Covers ((pullDatum b c L P).plan R).comparisons)
    (hr : (pullDatum b c L P).familyRooms R ι out)
    (E : ∀ i, PacketFlagEvaluation (affineCore b c L P.core) (out.test i))
    (hadmitted : rooms.accepts (pushRequest b c L R) ι
      (P.data.planned_response (pushRequest b c L R) ι (pushControlled b c L out)
        h hr (fun i => pushFlagEvaluation b c L (E i))).family
      (P.data.planned_response (pushRequest b c L R) ι (pushControlled b c L out)
        h hr (fun i => pushFlagEvaluation b c L (E i))).evaluation) :
    AffineRetainedEvaluation L P rooms R ι
      ((pullDatum b c L P).planned_response R ι out h hr E).family
      ((pullDatum b c L P).planned_response R ι out h hr E).evaluation := by
  let base := P.data.planned_response (pushRequest b c L R) ι (pushControlled b c L out)
    h hr (fun i => pushFlagEvaluation b c L (E i))
  exact {
    family := base.family
    evaluation := base.evaluation
    admitted := hadmitted
    output_family := rfl
    output_evaluation := HEq.rfl }

/-- Generated affine evaluations retain the same admitted base inputs as the
actual forward construction. Source: 04-calculus.tex:93–122,185–241. -/
def affineEvaluationRooms (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (rooms : DatumEvaluationRooms P.core P.data) :
    DatumEvaluationRooms (affineCore b c L P.core) (pullDatum b c L P) where
  accepts R ι out E := Nonempty (AffineRetainedEvaluation L P rooms R ι out E)

end Hilbert16.InversePackets.DatumEstimates

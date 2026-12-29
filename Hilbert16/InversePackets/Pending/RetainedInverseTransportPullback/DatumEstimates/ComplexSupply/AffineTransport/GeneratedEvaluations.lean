import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.EvaluationRooms
import Hilbert16.OrdinaryPacketPackages.Affine.Data
/-! # Generated affine evaluations with their full admitted base inputs -/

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

/-- Generated affine evaluations retain the same admitted base inputs as the
actual forward construction. Source: 04-calculus.tex:93–122,185–241. -/
def affineEvaluationRooms (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (rooms : DatumEvaluationRooms P.core P.data) :
    DatumEvaluationRooms (affineCore b c L P.core) (pullDatum b c L P) where
  accepts R ι out E := Nonempty (AffineRetainedEvaluation L P rooms R ι out E)

end Hilbert16.InversePackets.DatumEstimates

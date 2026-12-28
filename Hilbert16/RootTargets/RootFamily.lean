import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
/-
A first-band coupled family is one raw-root packet on every test.

No index precedes the first band, so each packet has an empty source family.
One differentiated bound supplies the common rate threshold, and the
numerical precision and prefactor comparisons are then vacuous.
Source: 03-separation.tex:174–205,270–294.
-/
namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The family bounds cover the raw root on the admitted first band when the root label is
requested. Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem root_cover_of_bounds {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
    {p : Fin m} (hp : p.val = 0) (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (i : ι) (sign : Bool) :
    ∀ z ∈ (A.test i).admittedRegion B.threshold sign p .band,
      z ∈ (E i).domain sign (PacketLabel.root m) := fun z hz =>
  (B.coverage i z hz.2).1 sign (PacketLabel.root m)
    (Or.inl ⟨p, prefixCoefficients (0 : Space m) p, (zero_band_raw_label hp (0 : Space m)).symm,
      hlabel sign, hz.1⟩)

/-- The first-band coupling of a controlled family, with empty sources.
Source: 03-separation.tex:174–205,270–294. -/
noncomputable def rootCoupledFamily
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (B : DifferentiatedPacketBounds A E) :
    CoupledFamily A E p (0 : Space m) where
  bounds := B
  packet := fun i sign =>
    rootCoupledPacket (E i) sign hp B.threshold (root_cover_of_bounds B hp hlabel i sign)
  sourceCount := 0
  sourcePrecision := 1
  sourcePrecision_positive := zero_lt_one
  commonBound := 1
  commonBound_positive := zero_lt_one
  source_count := fun _ _ => le_rfl
  source_precision := fun _ _ q => nomatch q
  source_prefactor := fun _ _ q => nomatch q
  source_cost := fun _ _ q => nomatch q
  join_precision := fun _ _ => le_rfl
  join_constant := fun _ _ => le_rfl

#print axioms root_cover_of_bounds
#print axioms rootCoupledFamily

end Hilbert16.RootTargets

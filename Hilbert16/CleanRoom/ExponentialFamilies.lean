import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.EliminationCenterPackages.Pending.MonomialCertifiedRebaseDomains
import Hilbert16.EliminationCenterPackages.Pending.MonomialCertifiedStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Angular starts and rebases for the displayed monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.EliminationCenterPackages Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)

/-- Later starts are realized on the actual certified family
over the input of the displayed exponential.
Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:46–77,315–354`. -/
theorem datum_starts :
    CertifiedFamilyStartRestrictions (datumOn C γ source.data).uniform_forward_anchors :=
  displayedSourceData_certifiedFamilyStartRestrictions C source.data γ (coeff C) (rep C)
    source.starts source.growth

theorem datum_rebase :
    CertifiedFamilyRebaseDomains (datumOn C γ source.data).uniform_forward_anchors :=
  displayedSourceData_certifiedFamilyRebaseDomains C source.data γ (coeff C) (rep C)
    source.rebases

#print axioms datum_starts
#print axioms datum_rebase

end Hilbert16.CleanRoom.Calculation.Exponential

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.Pending.DisplayedUseOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The caller item of a newly generated main use -/

set_option autoImplicit false

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A new main use retains its transition, explicit use or announced label as its caller item.
Source: 03-separation.tex:91–98; 04-calculus.tex:299–306,315–354. -/
theorem displayedMainUse_new_origin
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R R' : PacketRequest m n k b} (u : PacketDomainUse m)
    (hu : u ∈ displayedMainUses F C γ scaleCoeff R')
    (hnew : u ∉ displayedMainUses F C γ scaleCoeff R) :
    (∃ t ∈ R'.transitions, t ∉ R.transitions ∧
      u ∈ displayedTransitionMainUses F C γ scaleCoeff t) ∨
    (u ∈ R'.domainUses ∧ u ∉ R.domainUses) ∨
    ∃ x ∈ R'.labels, x ∉ R.labels ∧ u ∈ ownBandUses [displayedLabelUse C x] :=
  displayedMainUse_origin F C γ scaleCoeff hu hnew

#print axioms displayedMainUse_new_origin

end Hilbert16.ExponentialMonomial

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Core
import Hilbert16.ExponentialMonomial.DisplayedAtlas
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.Pending.DisplayedItemListsNhds
import Hilbert16.ExponentialMonomial.Pending.DisplayedItemListsOpen
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionListsBudget
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.RealMonomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Packet core of the displayed exponential monomial

Backgrounds, logarithms and the real regime stay with the original packet.
The central function is the sign-symmetric first-band monomial. Its formal series
is the leading monomial times the product of the later-rate units.
Source: 04-calculus.tex:337–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m n k : ℕ} {b : Space n}

/-- The displayed atlas, with the original background chart and real regime, and, item by item, the base
domains that the displayed preparation uses through the base items it generates (`displayedTransitionLists`,
`displayedLabelLists`, `displayedUseLists`). -/
def displayedCore {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketCore Tag F n b :=
  { C with
    tree := (displayedAtlas F C γ scaleCoeff scaleRep).tree
    raw := (displayedAtlas F C γ scaleCoeff scaleRep).raw
    raw_independent := (displayedAtlas F C γ scaleCoeff scaleRep).raw_independent
    central := (displayedAtlas F C γ scaleCoeff scaleRep).central
    central_holomorphic := (displayedAtlas F C γ scaleCoeff scaleRep).central_holomorphic
    root_coverage := (displayedAtlas F C γ scaleCoeff scaleRep).root_coverage
    root_identity := (displayedAtlas F C γ scaleCoeff scaleRep).root_identity
    coefficient := (displayedAtlas F C γ scaleCoeff scaleRep).coefficient
    terminal_identity := (displayedAtlas F C γ scaleCoeff scaleRep).terminal_identity
    absent_raw := (displayedAtlas F C γ scaleCoeff scaleRep).absent_raw
    realCentral := fun x hx => realSymmetricMonomialAt C γ x hx
    realRawRoot := by
      intro sign x hx
      rw [displayedAtlas_root F C γ scaleCoeff scaleRep sign]
      exact ⟨realSymmetricMonomialAt C γ x hx⟩
    realFunction := realMonomialFunction C γ
    realFunction_analytic := realMonomialFunction_analytic C γ
    realFunction_identity := fun x hx => realSymmetricMonomialAt_realFunction C γ x hx
    PrimitiveLift := Tag
    primitiveLift := id
    transitionDomains := displayedTransitionLists F C γ scaleCoeff scaleRep
    labelDomains := displayedLabelLists F C γ scaleCoeff scaleRep
    useDomains := displayedUseLists F C γ scaleCoeff scaleRep
    transitionDomains_nhds := (displayedItemLists_nhds F C γ scaleCoeff scaleRep).1
    labelDomains_nhds := (displayedItemLists_nhds F C γ scaleCoeff scaleRep).2.1
    useDomains_nhds := (displayedItemLists_nhds F C γ scaleCoeff scaleRep).2.2
    transitionDomains_open := (displayedItemLists_open F C γ scaleCoeff scaleRep).1
    labelDomains_open := (displayedItemLists_open F C γ scaleCoeff scaleRep).2.1
    useDomains_open := (displayedItemLists_open F C γ scaleCoeff scaleRep).2.2
    transitionDomains_budget := displayedTransitionLists_budget F C γ scaleCoeff scaleRep }

/-- The displayed core keeps the original background chart and real regime. -/
theorem displayedRestriction {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketRestriction C (displayedCore F C γ scaleCoeff scaleRep) where
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  real_subset := subset_rfl
  cofinal := by
    intro R
    refine ⟨R, packetRequest_refines_refl R, ?_⟩
    intro T
    exact Filter.Eventually.of_forall fun q => T.point_admissible q

/-- Sign-indexed lateral central formula for `displayedCore`: each central
representative `⟨sign, R⟩` of `symmetricMonomial C γ` is locally realized by
`PacketFormula.normalization sign C.firstBand (fun i => -γ i)` on its own room. -/
theorem displayedLateralCentralFormula {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketLateralCentralFormula C (displayedCore F C γ scaleCoeff scaleRep)
      (fun sign => PacketFormula.normalization sign C.firstBand (fun i => -γ i)) where
  restriction := displayedRestriction F C γ scaleCoeff scaleRep
  local_formula := by
    rintro ⟨sign, R⟩ x hx
    exact ⟨sign, bandMonomial_local_formula C sign C.firstBand γ R x hx⟩

theorem displayedCore_freeDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    (displayedCore F C γ scaleCoeff scaleRep).freeDomain = C.freeDomain := rfl

theorem displayedCore_real_identity {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : Space (n + k)) (hx : x ∈ (displayedCore F C γ scaleCoeff scaleRep).realDomain) :
    ((displayedCore F C γ scaleCoeff scaleRep).realCentral x hx).value =
      Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp (C.realLogarithm x hx i).value) :=
  realSymmetricMonomialAt_value C γ x hx

/-- The formal series is the leading monomial times the Taylor unit. -/
theorem displayedCore_formal {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) :
    ((displayedCore F C γ scaleCoeff scaleRep).tree.array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        ((taylorUnit C γ) sign).toHahnSeries :=
  taylorTree_formal C γ sign

#print axioms displayedCore
#print axioms displayedRestriction
#print axioms displayedLateralCentralFormula
#print axioms displayedCore_freeDomain
#print axioms displayedCore_real_identity
#print axioms displayedCore_formal

end Hilbert16.ExponentialMonomial

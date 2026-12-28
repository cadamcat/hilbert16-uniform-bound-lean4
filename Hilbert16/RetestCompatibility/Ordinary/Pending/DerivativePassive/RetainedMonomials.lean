import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailItems
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.MonomialTail
import Hilbert16.OwningSymbols.Pending.DisplayedBoundsLoss
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareItemFits
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareMono
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareTail
import Hilbert16.OwningSymbols.Pending.DisplayedRawFormula
import Hilbert16.OwningSymbols.Pending.OpenDisplayedPrepareFloor
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.PreparedLoss
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Prepared subtree tails with retained formal coefficients -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Hilbert16.ExponentialMonomial Set Filter
open scoped Topology

open private restrictedPacketAtlas
  from Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Restrict the prepared atlas to its prefix with the same coefficient functions.
Source: 04-calculus.tex:95–127,245–313. -/
theorem retainedPreparedTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    {Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q)
    (stable : PreparedDomainsStable M) (p : Fin m)
    (hp : 0 < p.val) (π : Space p.val)
    (hguard : ∀ R : PacketRequest m n k b, TailUsesGuarded R → TailUsesGuarded (M.prepare R))
    (hformula : ∀ sign α, UnderPrefix p π α → α.1.val ≠ m →
      ∃ f : PacketFormula C, LocalPacketFormula C (Q.raw sign α) f)
    (hlog : Q.logarithm = C.logarithm) (hbounds : LinearLossTransport M)
    (hmono : ∀ R R' : PacketRequest m n k b, R.Refines R' → (M.prepare R).Refines (M.prepare R'))
    (hfits : ∃ X : ItemDomainLists m n b, ∀ R R' : PacketRequest m n k b, R.Refines R' →
      DemandItemFits C X R R' (M.prepare (tailRequested p π R)) (M.prepare (tailRequested p π R')))
    (hfloor : ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p π) →
        DemandFloor C Lst E (M.prepare (tailRequested p π E)))
    {g : Bool → LiftedFunction Tag (n + k)} (hg : ∀ sign, Q.raw sign ⟨p.castSucc, π⟩ = g sign) :
    ∃ T : PacketTailCore C D p π g, T.KeepsOrders ∧ T.atlas = restrictedPacketAtlas Q p π ∧
      ∀ sign ν, (T.atlas.tree.array sign).coeff ν =
        if ∀ (j : Fin m) (hj : j.val < p.val),
            exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
          (Q.tree.array sign).coeff ν else 0 := by
  exact ⟨preparedSubtreeTailCoreOf C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg,
    preparedSubtreeTailCoreOf_keepsOrders C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg,
    rfl, preparedSubtreeTailCoreOf_coeff C D M stable p hp π hguard hformula hlog hbounds hmono hfits hfloor hg⟩

/-- The displayed monomial at the selected scale germs, with exactly
the zero-prefix restriction. Source: 04-calculus.tex:245–268,315–354. -/
def retainedMonomialCore (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    PacketTailCore C D p 0 (fun sign => bandMonomial C sign p γ) :=
  IndependentDerivatives.displayedMonomialTailCoreOf C D p hp γ hγ
    (monomialScaleData C γ).choose (monomialScaleData C γ).choose_spec.choose

/-- The displayed restriction keeps both orders.
Source: 04-calculus.tex:95–127,315–354. -/
theorem retainedMonomialCore_keeps (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    (retainedMonomialCore C D p hp γ hγ).KeepsOrders := by
  let scaleCoeff := (monomialScaleData C γ).choose
  let scaleRep := (monomialScaleData C γ).choose_spec.choose
  exact preparedSubtreeTailCoreOf_keepsOrders C D
    (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep)
    (displayedDomainsStable C γ scaleCoeff scaleRep) p hp 0
    (displayedPrepare_guarded C γ scaleCoeff scaleRep)
    (fun sign α hα hm => displayedRaw_formula_under C γ scaleCoeff scaleRep p hp sign α hα hm)
    rfl (displayedBounds_linearLoss C γ scaleCoeff scaleRep)
    (displayedPrepare_mono C γ scaleCoeff scaleRep)
    (displayedPrepare_itemFits C γ scaleCoeff scaleRep p)
    (displayedPrepare_open_floor C C.labelDomains_open C.useDomains_open
      C.transitionDomains_open γ scaleCoeff scaleRep p)
    (fun sign => displayedRaw_onPath C γ scaleCoeff scaleRep p hp hγ sign)

/-- The later monomial uses the displayed representatives and the zero-prefix
restriction of their Taylor atlas. Source: 04-calculus.tex:315–354,362–365. -/
theorem retainedMonomialTail_exists_items (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    ∃ T : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p γ),
      (T.KeepsOrders ∧
      T.atlas = restrictedPacketAtlas (displayedCore F C γ
        (monomialScaleData C γ).choose (monomialScaleData C γ).choose_spec.choose) p 0 ∧
      ∀ sign ν, (T.atlas.tree.array sign).coeff ν =
        if ∀ (j : Fin m) (_ : j.val < p.val), exponentCoordinates m ν j = 0 then
          ((taylorTree C γ).array sign).coeff ν else 0) ∧
      T.ReadsItems ∧ T.ReadsBeforeCeiling := by
  refine ⟨retainedMonomialCore C D p hp γ hγ, ⟨retainedMonomialCore_keeps C D p hp γ hγ, rfl, ?_⟩,
    Hilbert16.IndependentDerivatives.displayedMonomialTailCoreOf_readsItems C D p hp γ hγ (monomialScaleData C γ).choose
      (monomialScaleData C γ).choose_spec.choose,
    Hilbert16.IndependentDerivatives.displayedMonomialTailCoreOf_readsBeforeCeiling C D p hp γ hγ (monomialScaleData C γ).choose
      (monomialScaleData C γ).choose_spec.choose⟩
  let scaleCoeff := (monomialScaleData C γ).choose
  let scaleRep := (monomialScaleData C γ).choose_spec.choose
  exact preparedSubtreeTailCoreOf_coeff C D
    (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep)
    (displayedDomainsStable C γ scaleCoeff scaleRep) p hp 0
    (displayedPrepare_guarded C γ scaleCoeff scaleRep)
    (fun sign α hα hm => displayedRaw_formula_under C γ scaleCoeff scaleRep p hp sign α hα hm)
    rfl (displayedBounds_linearLoss C γ scaleCoeff scaleRep)
    (displayedPrepare_mono C γ scaleCoeff scaleRep)
    (displayedPrepare_itemFits C γ scaleCoeff scaleRep p)
    (displayedPrepare_open_floor C C.labelDomains_open C.useDomains_open
      C.transitionDomains_open γ scaleCoeff scaleRep p)
    (fun sign => displayedRaw_onPath C γ scaleCoeff scaleRep p hp hγ sign)

/-- The later monomial uses the displayed representatives and the zero-prefix
restriction of their Taylor atlas. Source: 04-calculus.tex:315–354,362–365. -/
theorem retainedMonomialTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    ∃ T : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p γ),
      T.KeepsOrders ∧
      T.atlas = restrictedPacketAtlas (displayedCore F C γ
        (monomialScaleData C γ).choose (monomialScaleData C γ).choose_spec.choose) p 0 ∧
      ∀ sign ν, (T.atlas.tree.array sign).coeff ν =
        if ∀ (j : Fin m) (_ : j.val < p.val), exponentCoordinates m ν j = 0 then
          ((taylorTree C γ).array sign).coeff ν else 0 := by
  obtain ⟨T, h, _⟩ := retainedMonomialTail_exists_items C D p hp γ hγ
  exact ⟨T, h⟩

/-- The two readings use the same displayed coefficients and scale representatives.
Source: 04-calculus.tex:245–268,315–354. -/
theorem retainedMonomialCore_atlas (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    (retainedMonomialCore C D p hp γ hγ).atlas =
      (retainedMonomialTail_exists C D p hp γ hγ).choose.atlas :=
  (retainedMonomialTail_exists C D p hp γ hγ).choose_spec.2.1.symm

/-- The literal monomial has the two relative source estimates before
selecting the family. Source: 03-separation.tex:174–205 and
04-calculus.tex:315–354,407–429. -/
theorem retainedMonomialCore_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    IndependentDerivatives.TailFactorTransport (retainedMonomialCore C D p hp γ hγ)
      (fun _ => 1 / 2) := by
  intro R hR hG W hW ι A E B K hK side
  obtain ⟨U, origin, _⟩ :=
    IndependentDerivatives.displayedMonomialTail_truncatedFactorTransport C D p hp γ hγ
      (monomialScaleData C γ).choose (monomialScaleData C γ).choose_spec.choose
      R hR hG W hW ι A E B K hK side
  exact ⟨U, origin⟩

end Hilbert16.RetestCompatibility.DerivativePassive

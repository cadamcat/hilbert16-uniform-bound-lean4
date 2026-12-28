import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.OwningSymbols.Pending.DisplayedBoundsLoss
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareItemFits
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareMono
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareTail
import Hilbert16.OwningSymbols.Pending.DisplayedRawFormula
import Hilbert16.OwningSymbols.Pending.OpenDisplayedPrepareFloor
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Tails of the later monomials

A monomial `∏_{q ≥ p} W_{q,p}^{γ_q}` in the rates from band `p` on is a tail at band `p`
with the zero prefix: the subtree of the displayed exponential monomial packet under its
band-`p` path label, whose raw is that monomial. Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The raw of the displayed core at the band-`p` path label of an exponent vanishing
before `p` is the band monomial. -/
theorem displayedRaw_onPath (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (p : Fin m) (hp : 0 < p.val) (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) (sign : Bool) :
    (displayedCore F C γ scaleCoeff scaleRep).raw sign ⟨p.castSucc, 0⟩ =
      bandMonomial C sign p γ := by
  have hm : (⟨p.castSucc, 0⟩ : PacketLabel m).1.val ≠ m := by
    simp only [Fin.val_castSucc]; exact p.isLt.ne
  have hagree : labelAgrees γ ⟨p.castSucc, 0⟩ := by
    intro i
    exact (hγ _ i.isLt).symm
  have hband : labelBand ⟨p.castSucc, (0 : Space p.val)⟩ hm = p := Fin.ext rfl
  have htail : tailExponent γ p = γ := by
    funext i
    unfold tailExponent
    split_ifs with h
    · exact (hγ i (Fin.lt_iff_val_lt_val.mp h)).symm
    · rfl
  change displayedRaw F C γ scaleCoeff scaleRep sign ⟨p.castSucc, 0⟩ = _
  rw [displayedRaw_of_tail F C γ scaleCoeff scaleRep sign _ (by simpa using hp.ne') hm hagree,
    hband, htail]

/-- The displayed evaluation uses the ordinary and path domains, its
label rooms and the given depth lifts. All four are retained at equal
backsteps. Source: 03-separation.tex:91–112, 04-calculus.tex:288–354. -/
theorem displayedDomainsStable (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PreparedDomainsStable (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) := by
  intro S W W' hW hW' h hB T E
  let left := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep S W hW
  let right := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep S W' hW'
  have rooms (sign : Bool) (j : Fin m) :
      (((T.weaken h).weaken left).geometry.room sign j) =
        (T.weaken right).geometry.room sign j :=
    ((T.weaken h).weaken_room_of_backstep left rfl sign j).trans
      ((T.weaken_room_of_backstep h hB sign j).trans
        (T.weaken_room_of_backstep right rfl sign j).symm)
  let depth : Bool → Fin (m + 1) → Tag :=
    fun sign => Fin.lastCases (E.terminalLift sign) (fun j => E.lift sign j)
  funext sign α
  change displayedCoveredDomain F C γ scaleCoeff scaleRep ((T.weaken h).weaken left)
      depth sign α ∩ displayedFactorRegion (E.weaken h) γ sign α =
    displayedCoveredDomain F C γ scaleCoeff scaleRep (T.weaken right)
      depth sign α ∩ displayedFactorRegion E γ sign α
  apply congrArg (fun U : Set ℂ => U ∩ displayedFactorRegion E γ sign α)
  unfold displayedCoveredDomain displayedLabelRoom
  simp only [rooms]
  rfl

/-- A band-`p` monomial with exponents vanishing before `p` is a tail at band `p`.
Source: 04-calculus.tex:315–354. -/
theorem laterMonomialTail_exists (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp : 0 < p.val) (γ : Space m) (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    ∃ T : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p γ), T.KeepsOrders := by
  obtain ⟨scaleCoeff, scaleRep, -⟩ := monomialScaleData C γ
  exact preparedSubtreeTail_exists C D (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep)
    (displayedDomainsStable C γ scaleCoeff scaleRep) p hp 0 (displayedPrepare_guarded C γ scaleCoeff scaleRep)
    (fun sign α hα hm => displayedRaw_formula_under C γ scaleCoeff scaleRep p hp sign α hα hm)
    rfl (displayedBounds_linearLoss C γ scaleCoeff scaleRep)
    (displayedPrepare_mono C γ scaleCoeff scaleRep)
    (displayedPrepare_itemFits C γ scaleCoeff scaleRep p)
    (displayedPrepare_open_floor C C.labelDomains_open C.useDomains_open
      C.transitionDomains_open γ scaleCoeff scaleRep p)
    (fun sign => displayedRaw_onPath C γ scaleCoeff scaleRep p hp hγ sign)

end Hilbert16.OwningSymbols

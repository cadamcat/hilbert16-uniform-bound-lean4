import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Common Taylor determinations for a finite set of children -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Retain the same current room and the same representatives for a smaller
set of factors. Source: 04-calculus.tex:291–308,315–346. -/
def TaylorRoom.restrictTerms {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) :
    TaylorRoom C sign band subterms where
  room := S.room
  factor := fun f => S.factor ⟨f.1, hfac f.2⟩
  factor_lift := fun f => S.factor_lift ⟨f.1, hfac f.2⟩

/-- The actual displayed term lists of all children retained by one source
truncation, concatenated before choosing any representatives. The next band
is nonterminal; terminal terms use the ordinary coefficient valuation.
Source: 04-calculus.tex:291–308,337–346. -/
def displayedChildrenTerms (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) (hnext : t.band.val + 1 < m) :
    List (TaylorTerm m (t.band.val + 1)) :=
  (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
    t.sign t.band t.prefixValues t.budget).terms.toList.flatMap fun a =>
      displayedTerms C γ t.sign ⟨t.band.val + 1, hnext⟩ (Fin.snoc t.prefixValues a)

end Hilbert16.ExponentialMonomial

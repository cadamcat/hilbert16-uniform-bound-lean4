import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Tails
/-! # The root and fringe requests on the actual backward interval

Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109,291–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected packet already covers every requested label of the
zero-prefix tail at this point. Source: 03-separation.tex:91–112 and
04-calculus.tex:95–109,245–268. -/
theorem packetTail_covers (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (R : PacketRequest m n k b) (h : PrefixTailRequest ⟨0, hm⟩ 0 R)
    (W : PacketRequest m n k b) (hw : (tailRequested ⟨0, hm⟩ 0 R).Refines W)
    (U : PacketTest F n b W) (E : PacketEvaluation C U) (z : ℂ)
    (cover : U.CoverAt E.domain E.backgroundRawDomain z)
    (sign : Bool) (α : PacketLabel m)
    (used : U.MainDemandAt (tailRequested ⟨0, hm⟩ 0 R) sign α z) :
    z ∈ ((packetTailCoreOfBase C D hm).evaluate R h W hw U E).domain sign α :=
  cover.1 sign α (tail_demand_inclusion hw.1 hw.2.2.2.1 used)

/-- The root uses the selected packet's own domains.
Source: 04-calculus.tex:46–77,95–109. -/
theorem packetTail_backstep (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m) :
    TailBackstepStable (packetTailCoreOfBase C D hm) where
  demand _ _ _ _ _ := rfl
  domain _ _ _ _ _ _ _ _ _ _ := rfl
  side _ _ _ _ := rfl
  covers := packetTail_covers C D hm

/-- Adding the retained transition terms to a fringe request reads only
the finite transition list. Source: 04-calculus.tex:46–77,95–109,291–313. -/
theorem fringeTail_backstep {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (ht : TailBackstepStable T) : TailBackstepStable (fringeTailCoreOf hm T) where
  demand R _ c hc _ :=
    ht.demand (fringeTailSourceRequest T.atlas R) (rootTailRequest hm _) c hc (rootTailRequest hm _)
  domain R _ c hc _ W hW hW' U E :=
    ht.domain (fringeTailSourceRequest T.atlas R) (rootTailRequest hm _) c hc
      (rootTailRequest hm _) W hW hW' U E
  side R c hc K := ht.side (fringeTailSourceRequest T.atlas R) c hc K
  covers R _ W hw U E z cover sign α used := by
    have le := fringeTailSourceRequest_refines hm T.atlas R
    exact ht.covers _ (rootTailRequest hm (fringeTailSourceRequest T.atlas R)) W hw U E z cover
      sign α (tail_demand_inclusion le.1 le.2.2.2.1 used)

end Hilbert16.IndependentDerivatives

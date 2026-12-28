import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CommonFamily
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.HistoriesOnCommonFamily
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Polynomial histories over common anchor tests

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Attach polynomial histories to the same common polynomial anchor tests.
The common bounds remain those of the supplied family; the member states
retain the actual context histories, original plan and polynomial lifts.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
def framePolyCommonHistories {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ K).working)
    {d : ℕ} (M : Fin d → Fin n → ℝ)
    (S : let R := (framePolyControlPlan A p D K).working
      let base := framePolyBase prepare (Q R) K
      let O := (D.plan base).working
      FramePolyCommonFamily D A p base R (framePolyTargetsToContext A p R O T) g M) :
    let I := (framePolyCommonTests D A p prepare refines Q hQ K T g M S).val
    {Hs : ℕ → FramePolyHistory D A p prepare Q g //
      ∀ q, (Hs q).input = K ∧ (Hs q).context = S.histories q ∧
        (Hs q).state.request = (framePolyPlan A p D prepare refines Q hQ K).working ∧
        HEq ((Hs q).state.family.test ()) (I.family.test q) ∧
        ((Hs q).state.evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ J : PacketRequest m n k b, J.GrowthExtension K →
          PacketLabelGrowth (Hs q).state.family (Hs q).state.evaluation J (g J)} := by
  classical
  apply Classical.choice
  let R := (framePolyControlPlan A p D K).working
  let base := framePolyBase prepare (Q R) K
  let O := (D.plan base).working
  have hPO : (prepare (Q R)).Refines O :=
    (framePolyBase_refines prepare (Q R) K).trans (D.plan base).refines
  have hjoins : O.retainedJoins = K.retainedJoins :=
    (D.availability.initial_joins base).trans
      ((L.prepare_joinControls (Q R)).1.trans (hQjoin R).1)
  obtain ⟨Hs, hHs⟩ := framePolyHistoriesOnCommonFamily_exists D hstates Src prepare refines W L
    A index hindex p Q g hQ hrule K O S.refines hPO hjoins ℕ
      S.tests.family S.tests.evaluation S.histories
      (fun q => (S.correspondence q).1) (fun q => (S.correspondence q).2.1)
      (fun q => (S.correspondence q).2.2.1)
  refine ⟨⟨Hs, fun q => ⟨(hHs q).1, (hHs q).2.1, (hHs q).2.2.1,
    (hHs q).2.2.2.1, ?_, ?_⟩⟩⟩
  · exact (hHs q).2.2.2.2.trans
      (funext fun sign => funext fun j => (S.lifts q sign j).symm)
  · intro J hJ
    apply (Hs q).growth J
    change J.Refines (Hs q).state.request
    rw [(hHs q).2.2.1]
    exact hJ.refines.trans (framePolyPlan A p D prepare refines Q hQ K).refines

end Hilbert16.FramePolynomial

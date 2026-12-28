import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Apply framePolyHistoryOfContext at each supplied history after rewriting
its request with hrequest, retaining input K and that exact history.
The request equality follows by frameOverlay congruence. Apply
PacketTest.weaken_heq to htests with the two overlay refinements.
Compose the stored polynomial lift equality with hlifts; these singleton
bounds are not used to construct a common differentiated bound. -/
/-- Polynomial histories on specified actual context histories of one family.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
theorem framePolyHistoriesOnCommonFamily_exists {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K O : PacketRequest m n k b)
    (hRO : (framePolyControlPlan A p D K).working.Refines O)
    (hPO : (prepare (Q (framePolyControlPlan A p D K).working)).Refines O)
    (hjoins : O.retainedJoins = K.retainedJoins)
    (κ : Type) (T : ControlledPacketTests F b O κ)
    (E : ∀ i, PacketEvaluation C (T.test i))
    (histories : κ → D.availability.History)
    (hrequest : ∀ i, (D.availability.state (histories i)).request = O)
    (htests : ∀ i, HEq ((D.availability.state (histories i)).family.test ()) (T.test i))
    (hlifts : ∀ i, ((D.availability.state (histories i)).evaluation ()).lift = (E i).lift) :
    ∃ Hs : κ → FramePolyHistory D A p prepare Q g,
      ∀ i, (Hs i).input = K ∧ (Hs i).context = histories i ∧
        (Hs i).state.request = (framePolyControlPlan A p D K).working.frameOverlay O ∧
        HEq ((Hs i).state.family.test ())
          ((T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i) ∧
        ((Hs i).state.evaluation ()).lift = (E i).lift := by
  have hPOi (i : κ) :
      (prepare (Q (framePolyControlPlan A p D K).working)).Refines
        (D.availability.state (histories i)).request := by
    rw [hrequest i]
    exact hPO
  have hjoinsi (i : κ) :
      (D.availability.state (histories i)).request.retainedJoins = K.retainedJoins := by
    rw [hrequest i]
    exact hjoins
  let Hs : κ → FramePolyHistory D A p prepare Q g := fun i =>
    framePolyHistoryOfContext D hstates Src prepare refines W L A index hindex p Q g hQ
      hrule K (histories i) (hPOi i) (hjoinsi i)
  refine ⟨Hs, fun i => ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · change (framePolyControlPlan A p D K).working.frameOverlay
        (D.availability.state (histories i)).request =
      (framePolyControlPlan A p D K).working.frameOverlay O
    rw [hrequest i]
  · change HEq
        (((D.availability.state (histories i)).family.test ()).weaken
          (PacketRequest.frameOverlay_refines_right (Hs i).refines))
        ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hRO))
    exact PacketTest.weaken_heq (hrequest i)
      (by
        change (framePolyControlPlan A p D K).working.frameOverlay
            (D.availability.state (histories i)).request =
          (framePolyControlPlan A p D K).working.frameOverlay O
        rw [hrequest i])
      (htests i)
      (PacketRequest.frameOverlay_refines_right (Hs i).refines)
      (PacketRequest.frameOverlay_refines_right hRO)
  · change ((Hs i).evaluation ()).lift = (E i).lift
    exact (funext fun sign => funext fun j => (Hs i).lifts () sign j).trans (hlifts i)

end Hilbert16.FramePolynomial

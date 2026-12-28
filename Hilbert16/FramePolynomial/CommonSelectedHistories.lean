import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.CommonFamily
import Hilbert16.FramePolynomial.CommonHistories
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Exact member states of common polynomial anchor families

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Store the given common polynomial evaluation and bounds as the exact
member states over the same actual context histories. No equality of the
context state's controlled family data with the common family is required.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
def framePolyCommonSelectedHistories {C : PacketCore Tag F n b} (D : PacketData C)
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
    let B : DifferentiatedPacketBounds I.family I.evaluation := S.bounds
    {Hs : ℕ → FramePolySelectedHistory D A p prepare Q g //
      ∀ q, (Hs q).source.input = K ∧ (Hs q).source.context = S.histories q ∧
        (Hs q).state = {
          request := (framePolyPlan A p D prepare refines Q hQ K).working
          family := I.family.reindex (fun _ : Unit => q)
          evaluation := fun _ => I.evaluation q
          bounds := B.reindex (fun _ : Unit => q) }} := by
  let I := (framePolyCommonTests D A p prepare refines Q hQ K T g M S).val
  let B : DifferentiatedPacketBounds I.family I.evaluation := S.bounds
  let baseHistories := framePolyCommonHistories D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hrule K T M S
  let Hs := fun q => framePolySelectedHistoryOfFamily (baseHistories.val q) I.family I.evaluation B q
    (baseHistories.property q).2.2.1 (baseHistories.property q).2.2.2.1
    (baseHistories.property q).2.2.2.2.1
    (fun J hJ => framePolyLabelGrowth_reindex I.family I.evaluation (fun _ : Unit => q)
      J (g J) (S.growth J hJ))
  exact ⟨Hs, fun q => ⟨(baseHistories.property q).1, (baseHistories.property q).2.1, rfl⟩⟩

end Hilbert16.FramePolynomial

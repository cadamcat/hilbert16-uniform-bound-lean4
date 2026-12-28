import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CanonicalJoint
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Canonical joint rules after finite context-domain cuts

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The polynomial context cut and its background expansion preserve
the asked derivative words. The library then reads its own word map. -/
theorem framePolyCanonicalCut_readsWords {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (words : PreparationReadsWords prepare) :
    PreparationReadsWords (fun R => prepare (frameContextSourceRequest C (frameJointRequest A p G G₀ R))) := by
  intro R R' sub
  exact words (R := frameContextSourceRequest C (frameJointRequest A p G G₀ R))
    (Q := frameContextSourceRequest C (frameJointRequest A p G G₀ R')) sub

/-- A polynomial extension reads both preparations at the same requested words. -/
theorem framePolynomialExtension_readsWords {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    {prepare : PacketRequest m n k b → PacketRequest m n k b} (words : PreparationReadsWords prepare) :
    PreparationReadsWords (fun R => OwningSymbols.unionReq (prepare R)
      (prepare (frameContextSourceRequest C (frameJointRequest A p G G₀ R)))) := by
  intro R U subset
  let cut := fun V => frameContextSourceRequest C (frameJointRequest A p G G₀ V)
  exact Finset.union_subset_union (words subset) (words (R := cut R) (Q := cut U) subset)

/- Use the original canonical joint rule and growth law.
Compose its source refinement with the context cut; the join controls are unchanged.
The frame overlay takes its ordinary room from the base request, so the same
product rule applies to the same family, seed and bounds after composing hX. -/
/-- The literal context cut of the canonical source request retains its joint
rule, growth shape law and join controls.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,245–313. -/
theorem framePolyCanonicalCutJoint {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ)
    (hG : ∀ e (R R' : PacketRequest m n k b), R.SameGrowthShape R' → G e R = G e R')
    (G₀ : PacketRequest m n k b → ℝ)
    (hG₀ : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → G₀ R = G₀ R') :
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)
    let g := framePolyGrowthBound A p G G₀
    (∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → g R = g R') ∧
    (∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R)) ∧
    (∀ R, (Q R).SameJoinControls R) ∧ FrameProductRule A p G G₀ Q g := by
  have hcanon := framePolyCanonicalJoint A p G hG G₀ hG₀
  refine ⟨hcanon.1, fun R => (hcanon.2.1 R).trans (frameContextSourceRequest_refines C _),
    fun R => hcanon.2.2.1 R, ?_⟩
  intro R O hX hR κ T₀ u Z seed B c₀ hc₀ inp hinp hseed hgrowth hG₀' t Y pick seed' hYpick hYnone hseed'
  have hX' : (frameJointRequest A p G G₀ R).Refines O :=
    (frameContextSourceRequest_refines C (frameJointRequest A p G G₀ R)).trans hX
  exact @hcanon.2.2.2 R O hX' hR κ T₀ u Z seed B c₀ hc₀ inp hinp hseed hgrowth hG₀' t Y pick seed' hYpick hYnone hseed'

end Hilbert16.FramePolynomial

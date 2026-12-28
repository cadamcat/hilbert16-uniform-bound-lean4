import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepRequests
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.ProductEvalWeaken
import Hilbert16.OwningSymbols.Pending.ProductEvaluation
import Hilbert16.OwningSymbols.Pending.ProductGrowth
import Hilbert16.OwningSymbols.Pending.ProductOccurrences
import Hilbert16.OwningSymbols.Pending.ProductTransitions
import Hilbert16.OwningSymbols.Pending.SumEvalWeaken
import Hilbert16.OwningSymbols.Pending.SumEvaluation
import Hilbert16.OwningSymbols.Pending.SumLabelBounds
import Hilbert16.OwningSymbols.Pending.SumTransitions
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The finite sums and products on a longer backward interval

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,245–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open private rootPair_mem_prodFiber from Hilbert16.OwningSymbols.Pending.ProductGrowth
open private normalDomain from Hilbert16.OwningSymbols.Pending.TailNormal
open private sumLabel_mem from Hilbert16.OwningSymbols.Pending.SumLabelBounds
open private congrDomain mainDemand_testDomain from Hilbert16.OwningSymbols.Pending.TailCongr

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

/-- Normalization keeps the old domain on the chosen prefix.
Source: 04-calculus.tex:95–109,245–268. -/
theorem normalTail_backstep (T : PacketTailCore C D p π g) (ht : TailBackstepStable T) :
    TailBackstepStable (normalTailCoreOf T) := by
  classical
  refine ⟨ht.demand, ?_, ht.side, ?_⟩
  · intro R hR c hc hX W hW hW' U E
    funext sign α
    change normalDomain T (R := R.withBackstep c hc) hX (hW := hW') (Tt := U) (E := E) sign α =
      normalDomain T hR (hW := hW) (Tt := U) (E := E) sign α
    unfold normalDomain
    rw [ht.domain R hR c hc hX W hW hW' U E]
  · intro R hR W hW U E z cover sign α used
    change z ∈ normalDomain T hR (hW := hW) (Tt := U) (E := E) sign α
    unfold normalDomain
    split
    · exact ht.covers R hR W hW U E z cover sign α used
    · exact Set.mem_univ _

/-- A germ-equivalent root uses the same intersection with the ordinary
and path domains of the fixed test. Source: 04-calculus.tex:95–109,223–241. -/
theorem congrTail_backstep (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (h sign))
    (hind : ∀ sign, (h sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (h sign) f)
    (ht : TailBackstepStable T) :
    TailBackstepStable (congrTailCoreOf T hp hg hind hform) := by
  refine ⟨ht.demand, ?_, ht.side, ?_⟩
  · intro R hR c hc hX W hW hW' U E
    funext sign α
    change congrDomain T (R := R.withBackstep c hc) hX hW' (Tt := U) (E := E) sign α =
      congrDomain T hR hW (Tt := U) (E := E) sign α
    unfold congrDomain
    rw [ht.domain R hR c hc hX W hW hW' U E]
  · intro R hR W hW U E z cover sign α used
    have old := ht.covers R hR W hW U E z cover sign α used
    change z ∈ congrDomain T hR hW (Tt := U) (E := E) sign α
    unfold congrDomain
    split
    · have hdom := mainDemand_testDomain used
      exact ⟨⟨old, hdom.1⟩, hdom.2⟩
    · exact old

set_option maxHeartbeats 1600000 in
/-- The selected summands use the same labels on the longer interval,
so their input domains and all terminal cuts are unchanged.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:95–109,245–313. -/
theorem sumTail_backstep (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h)
    (h₁ : TailBackstepStable T₁) (h₂ : TailBackstepStable T₂) :
    TailBackstepStable (sumTailCoreOf T₁ T₂) := by
  have spec := (summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR c hc hX
    let X := R.withBackstep c hc
    have h0 := R.backstep_positive.trans_le hc
    have e₁ : firstSummandDemand T₁ T₂ X hX =
        setBackstep c h0 (firstSummandDemand T₁ T₂ R hR) :=
      h₁.demand _ (spec.tail R hR) c hc (spec.tail X hX)
    have e₂ : secondSummandDemand T₁ T₂ X hX =
        setBackstep c h0 (secondSummandDemand T₁ T₂ R hR) :=
      h₂.demand _ (spec.tail R hR) c hc (spec.tail X hX)
    have base : tailRequested p π X = setBackstep c h0 (tailRequested p π R) := rfl
    have join : sumDemand T₁ T₂ X hX = setBackstep c h0 (sumDemand T₁ T₂ R hR) := by
      unfold sumDemand
      rw [e₁, e₂, base, setBackstep_union, setBackstep_union]
    change leafRoomRequestSelected [T₁.atlas, T₂.atlas] (sumCutLabels T₁ T₂ R)
      (sumDemand T₁ T₂ X hX) = _
    rw [join]
    exact setBackstep_leaf c h0 _ _ _
  · intro R hR c hc hX W hW hW' U E
    let X := R.withBackstep c hc
    have hl := (firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW
    have hr := (secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW
    have hl' := (firstSummandLeafDemand_refines T₁ T₂ X hX).trans hW'
    have hr' := (secondSummandLeafDemand_refines T₁ T₂ X hX).trans hW'
    exact sumEvalSpec_domain_congr_requests
      (sumEvaluation_with_zero T₁ T₂ X
        (T₁.evaluate _ (spec.tail X hX) W hl' U E)
        (T₂.evaluate _ (spec.tail X hX) W hr' U E)).choose_spec.1
      (sumEvaluation_with_zero T₁ T₂ R
        (T₁.evaluate _ (spec.tail R hR) W hl U E)
        (T₂.evaluate _ (spec.tail R hR) W hr U E)).choose_spec.1
      (h₁.domain _ (spec.tail R hR) c hc (spec.tail X hX) W hl hl' U E)
      (h₂.domain _ (spec.tail R hR) c hc (spec.tail X hX) W hr hr' U E)
  · intro R c hc K
    exact congrArg₂ max (congrArg₂ max
      (h₁.side (summandRequest T₁.atlas T₂.atlas R) c hc K)
      (h₂.side (summandRequest T₁.atlas T₂.atlas R) c hc K))
      ((sumTransitions_backstep T₁ T₂).choose_spec.2.1 R c hc K)
  · intro R hR W hW U E z cover sign α used
    have hl := (firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW
    have hr := (secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW
    have dom := (sumEvaluation_with_zero T₁ T₂ R
      (T₁.evaluate _ (spec.tail R hR) W hl U E)
      (T₂.evaluate _ (spec.tail R hR) W hr U E)).choose_spec.1.1
    let Q := tailRequested p π (summandRequest T₁.atlas T₂.atlas R)
    have labs : (tailRequested p π R).labels ⊆ Q.labels := by
      rintro ⟨_, _⟩ ha
      exact sumLabel_mem T₁ T₂ R ha
    have uses : ∀ v ∈ (tailRequested p π R).domainUses, v ∈ Q.domainUses :=
      fun _ hv => List.mem_append_left _ hv
    have hd := tail_demand_inclusion labs uses used
    have both : z ∈ (T₁.evaluate _ (spec.tail R hR) W hl U E).domain sign α ∩
        (T₂.evaluate _ (spec.tail R hR) W hr U E).domain sign α :=
        ⟨h₁.covers _ (spec.tail R hR) W hl U E z cover sign α hd,
         h₂.covers _ (spec.tail R hR) W hr U E z cover sign α hd⟩
    rw [← dom sign α] at both
    exact both

/-- At the root the two operands are those of the selected prefix.
Elsewhere all pairs of the finite convolution are evaluated at the same
covered point. Source: 03-separation.tex:91–112 and 04-calculus.tex:95–109,245–313. -/
theorem productEval_covers {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {R W S₁ S₂ S : PacketRequest m n k b} {U : PacketTest F n b W}
    {E : PacketEvaluation C U} {L₁ : TailEvalOn S₁ V₁ E} {L₂ : TailEvalOn S₂ V₂ E}
    {L : TailEvalOn S (productAtlas hN₁ hN₂) E}
    (domains : ProductEvalDomains hN₁ hN₂ L₁ L₂ L) {z : ℂ}
    (left : ∀ sign α, U.MainDemandAt (tailRequested p π (factorRequest V₁ V₂ true R))
      sign α z → z ∈ L₁.domain sign α)
    (right : ∀ sign α, U.MainDemandAt (tailRequested p π' (factorRequest V₁ V₂ false R))
      sign α z → z ∈ L₂.domain sign α)
    (sign : Bool) (α : PacketLabel m)
    (used : U.MainDemandAt (tailRequested p (π + π') R) sign α z) :
    z ∈ L.domain sign α := by
  by_cases eq : α = ⟨p.castSucc, π + π'⟩
  · subst α
    rw [domains.1 sign]
    have hq := rootPair_mem_prodFiber hN₁ hN₂ sign
    exact ⟨left sign _ (product_factor_demand hN₁ hN₂ true hq used),
      right sign _ (product_factor_demand hN₁ hN₂ false hq used)⟩
  · obtain ⟨d, μ⟩ := α
    rw [domains.2 sign d μ eq]
    refine Set.mem_iInter.mpr fun q => ?_
    exact ⟨left sign _ (product_factor_demand hN₁ hN₂ true q.property used),
      right sign _ (product_factor_demand hN₁ hN₂ false q.property used)⟩

set_option maxHeartbeats 1600000 in
/-- The selected product fibers use the same labels on the longer interval,
so their input domains and all terminal cuts are unchanged.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:95–109,245–313. -/
theorem normalProductTail_backstep (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂)
    (h₁ : TailBackstepStable T₁) (h₂ : TailBackstepStable T₂) :
    TailBackstepStable (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ' control) := by
  have spec := factorSpec hN₁ hN₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR c hc hX
    let X := R.withBackstep c hc
    have h0 := R.backstep_positive.trans_le hc
    have e₁ : leftDemand T₁ T₂ hN₁ hN₂ X hX =
        setBackstep c h0 (leftDemand T₁ T₂ hN₁ hN₂ R hR) :=
      h₁.demand _ (spec.tail true R hR) c hc (spec.tail true X hX)
    have e₂ : rightDemand T₁ T₂ hN₁ hN₂ X hX =
        setBackstep c h0 (rightDemand T₁ T₂ hN₁ hN₂ R hR) :=
      h₂.demand _ (spec.tail false R hR) c hc (spec.tail false X hX)
    have base : tailRequested p (π + π') X = setBackstep c h0 (tailRequested p (π + π') R) := rfl
    have join : productDemand T₁ T₂ hN₁ hN₂ X hX = setBackstep c h0 (productDemand T₁ T₂ hN₁ hN₂ R hR) := by
      unfold productDemand
      rw [e₁, e₂, base, setBackstep_union, setBackstep_union]
    change leafRoomRequestSelected [T₁.atlas, T₂.atlas] (productCutLabels T₁ T₂ R)
      (productDemand T₁ T₂ hN₁ hN₂ X hX) = _
    rw [join]
    exact setBackstep_leaf c h0 _ _ _
  · intro R hR c hc hX W hW hW' U E
    let X := R.withBackstep c hc
    have hl := (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW
    have hr := (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW
    have hl' := (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ X hX).trans hW'
    have hr' := (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ X hX).trans hW'
    exact productEvalDomains_congr_requests hN₁ hN₂
      (productEvaluation_exists T₁ T₂ hN₁ hN₂ X
        (T₁.evaluate _ (spec.tail true X hX) W hl' U E)
        (T₂.evaluate _ (spec.tail false X hX) W hr' U E)).choose_spec.2
      (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
        (T₁.evaluate _ (spec.tail true R hR) W hl U E)
        (T₂.evaluate _ (spec.tail false R hR) W hr U E)).choose_spec.2
      (h₁.domain _ (spec.tail true R hR) c hc (spec.tail true X hX) W hl hl' U E)
      (h₂.domain _ (spec.tail false R hR) c hc (spec.tail false X hX) W hr hr' U E)
  · intro R c hc K
    exact congrArg₂ max (congrArg₂ max
      (h₁.side (factorRequest T₁.atlas T₂.atlas true R) c hc K)
      (h₂.side (factorRequest T₁.atlas T₂.atlas false R) c hc K))
      ((productTransitions_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.2.1 R c hc K)
  · intro R hR W hW U E z cover
    have hl := (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW
    have hr := (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW
    exact productEval_covers (R := R) hN₁ hN₂
      (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
        (T₁.evaluate _ (spec.tail true R hR) W hl U E)
        (T₂.evaluate _ (spec.tail false R hR) W hr U E)).choose_spec.2
      (h₁.covers _ (spec.tail true R hR) W hl U E z cover)
      (h₂.covers _ (spec.tail false R hR) W hr U E z cover)

/-- The product first normalizes its original factors at their chosen prefixes.
Source: 04-calculus.tex:245–313,407–429. -/
theorem productTail_backstep (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : TailProductControl T₁ T₂) (h₁ : TailBackstepStable T₁)
    (h₂ : TailBackstepStable T₂) :
    TailBackstepStable (productTailCoreOf T₁ T₂ hπ hπ' control) :=
  normalProductTail_backstep _ _ (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1
    hπ hπ' control (normalTail_backstep T₁ h₁) (normalTail_backstep T₂ h₂)

end Hilbert16.IndependentDerivatives

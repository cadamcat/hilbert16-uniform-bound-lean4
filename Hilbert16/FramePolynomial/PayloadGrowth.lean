import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedAvailability
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadAvailability
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Growth on retained polynomial payload histories -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Adding payload domains keeps the growth threshold, its expression witnesses
and all four raw estimates at the original request constant.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–313. -/
theorem framePolyPayloadEvaluation_labelGrowth {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R J : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyGuardedCore A p) (T.test i)} {g : ℝ}
    (h : PacketLabelGrowth T E J g) :
    PacketLabelGrowth T (fun i => framePolyPayloadEvaluation A p Z (E i)) J g :=
  ItemGuard.growth (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) h

/-- Every stored state of the original polynomial availability has the original request
growth constant. Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:288–313. -/
theorem framePolyRequestAvailability_growth {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    AvailabilityLabelGrowth
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) g :=
  fun (h : FramePolyRequestHistory D A p prepare Q g) J hJ => h.growth J hJ

/-- Original context and library data supply growth on every actual stored
history after copying its evaluations to the chosen payload. No growth or
availability on that payload is an input.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:288–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadStoredState_growth {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    let V₀ := framePolyGuardedRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    ∀ h (J : PacketRequest m n k b), J.Refines (V₀.state h).request →
      PacketLabelGrowth (V₀.state h).family
        (fun u => framePolyPayloadEvaluation A p Z ((V₀.state h).evaluation u)) J (g J) := by
  exact ItemGuard.availability_storedGrowth (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z)
    (framePolyRequestAvailability_growth D hstates Src prepare refines W L A index hindex p
      Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule)

private theorem retainedStateGrowth {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (S : PacketPathState (framePolyPayloadCore A p Z))
    (S₀ : PacketPathState (framePolyGuardedCore A p))
    (hR : S.request = S₀.request) (hT : HEq S.family S₀.family)
    (hE : HEq S.evaluation (fun u => framePolyPayloadEvaluation A p Z (S₀.evaluation u)))
    (g : PacketRequest m n k b → ℝ)
    (hg : ∀ J : PacketRequest m n k b, J.Refines S₀.request →
      PacketLabelGrowth S₀.family
        (fun u => framePolyPayloadEvaluation A p Z (S₀.evaluation u)) J (g J)) :
    ∀ J : PacketRequest m n k b, J.Refines S.request →
      PacketLabelGrowth S.family S.evaluation J (g J) := by
  rcases S with ⟨R, T, E, B⟩
  rcases S₀ with ⟨R₀, T₀, E₀, B₀⟩
  dsimp only at hR hT hE hg ⊢
  cases hR
  cases eq_of_heq hT
  cases eq_of_heq hE
  exact hg

/-- Retained payload availability has the original library growth at every
stored state. This retains the same history correspondence and every next
choice, so its state growth also supplies growth after each later request.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,288–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadAvailability_growth_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    let V₀ := framePolyGuardedRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    ∃ V : PacketAvailability (framePolyPayloadCore A p Z)
        (framePolyPayloadPlan A p Z D prepare refines Q hQ),
      V.History = V₀.History ∧
      ∃ projection : V.History → V₀.History,
        Function.Bijective projection ∧
        (∀ h, (V.state h).request = (V₀.state (projection h)).request ∧
          HEq (V.state h).family (V₀.state (projection h)).family ∧
          HEq (V.state h).evaluation
            (fun u => framePolyPayloadEvaluation A p Z ((V₀.state (projection h)).evaluation u))) ∧
        (∀ h (R' : PacketRequest m n k b)
          (hr : LaterRequestExtension (V.state h).request R')
          (hr₀ : LaterRequestExtension (V₀.state (projection h)).request R')
          (held : HeldDemandsKept (V.state h).request R')
          (held₀ : HeldDemandsKept (V₀.state (projection h)).request R'),
          projection (V.next h R' hr held) = V₀.next (projection h) R' hr₀ held₀) ∧
        AvailabilityLabelGrowth V g := by
  intro V₀
  obtain ⟨V, hHistory, projection, hbij, hstate, hnext⟩ :=
    framePolyPayloadAvailability_exists D hstates Src prepare refines W L A index hindex p
      Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
  refine ⟨V, hHistory, projection, hbij, hstate, hnext, ?_⟩
  intro h
  exact retainedStateGrowth A p Z (V.state h) (V₀.state (projection h))
    (hstate h).1 (hstate h).2.1 (hstate h).2.2 g
    (framePolyPayloadStoredState_growth D hstates Src prepare refines W L A index hindex p
      Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule (projection h))

end Hilbert16.FramePolynomial

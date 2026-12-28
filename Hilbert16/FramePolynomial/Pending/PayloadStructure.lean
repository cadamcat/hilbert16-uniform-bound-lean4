import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FramePolyRoom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Structural data of native polynomial payload plans -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Payload guards retain the original determination coherence at the same
finite order for every plan. Equal independent inputs and lifts identify
both ordinary and flag representatives.
Source: 04-calculus.tex:46–77,245–313. -/
theorem framePolyPayloadCoherence {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (Z : ItemDomainLists m n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (framePolyPayloadCore A p Z) R) :
    PacketCoherence (framePolyPayloadCore A p Z) (polyCoherenceOrder A p D) plan := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' _ _ => ?_,
    fun R R' ι ι' Atests Atests' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'


/-- The actual overlaid payload plan retains its ordinary-domain admission.
Only domain lists change; the original ordinary domain and control request
are retained. Source: 04-calculus.tex:46–77,95–158,245–313. -/
theorem framePolyPayloadPlan_ordinaryRoom {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈
      (framePolyPayloadPlan A p Z D prepare refines Q hQ R).working.ordinary.larger) :
    t ∈ (framePolyPayloadCore A p Z).ordinaryDomain :=
  framePolyPlan_ordinaryRoom A p D prepare refines Q hQ R t ht

end Hilbert16.FramePolynomial

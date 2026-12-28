import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Coherence of the frame polynomial core

Source: 04-calculus.tex:46–77,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- **Coherence of the polynomial core for every plan.** The polynomial core's coherence at the coherence order of the
proved construction holds for every plan of the core (it reads only the core's atoms).
Source: 04-calculus.tex:46–77,245–313. -/
theorem framePolyCoherence {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (framePolyCore A p) R) :
    PacketCoherence (framePolyCore A p) (polyCoherenceOrder A p D) plan := by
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

end Hilbert16.FramePolynomial

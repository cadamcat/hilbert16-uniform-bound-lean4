import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.SectionAnswers
import Hilbert16.CleanRoom.SectionCoherence
import Hilbert16.CleanRoom.SectionRegime
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
/-! # The joint law of a list on the zero section

The joint law of a list over a served chart follows from a regime of the frame, the rooms, the
coherence of the members and the answers of the list. Each of these restricts to the zero
section: the regime by a vanishing displacement, the rooms and the coherence member by member,
the answers over a served chart of the section core with the section chart, the marks and the
power of the old one. So the restricted list has its joint law over the section core.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105`; `05-elimination.tex:723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth

/-- The joint law of a finite list over a served chart from a regime of the frame, the rooms, the
coherence of the members and the answers of the list.
Source: `04-calculus.tex:34–77,95–134,223–241`. -/
def AnsweredJointLaw : Prop :=
  ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (V : ServedChart C) (Y : Fin s → FrameAtom C), Nonempty (PacketRegimeWitness C) →
    (∀ e, C.realDomain ⊆ (Y e).core.realDomain) → (∀ e, Coherent (Y e).core) →
    (∃ G : Fin s → PacketRequest m n k b → ℝ, (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
      Nonempty (ListAnswers V Y G)) → JointLaw C Y

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k}

/-- The zero section of a list with answers over a served chart has a joint law over every served chart of the section
core with the section chart, the marks and the power of the old one. -/
theorem sectionJointLaw_of_answers (joint : AnsweredJointLaw) {C : PacketCore Tag F (n + 1) 0} (V : ServedChart C)
    (Y : Fin s → FrameAtom C) (regime : Nonempty (PacketRegimeWitness C))
    (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain) (coherent : ∀ e, Coherent (Y e).core)
    (answers : ∃ G : Fin s → PacketRequest m (n + 1) k (0 : Space (n + 1)) → ℝ,
      (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧ Nonempty (ListAnswers V Y G))
    (V' : ServedChart (sectionCore C)) (hchart : V'.chart = sectionCore V.chart) (hmark : V'.mark = V.mark)
    (hpower : V'.power = V.power) :
    JointLaw (sectionCore C) (fun e => sectionFrameAtom (Y e)) := by
  obtain ⟨A⟩ := regime
  obtain ⟨G, shape, ⟨X⟩⟩ := answers
  exact joint (sectionCore C) V' (fun e => sectionFrameAtom (Y e)) (sectionRegime A)
    (fun e => preimage_mono (room e)) (fun e => coherent_section (coherent e))
    ⟨fun e Q' => G e (thickenPacketRequest Q'), sectionAnswers_shape shape,
      ⟨sectionAnswers X shape V' hchart hmark hpower⟩⟩

#print axioms sectionJointLaw_of_answers

end Hilbert16.CleanRoom.SectionLaw

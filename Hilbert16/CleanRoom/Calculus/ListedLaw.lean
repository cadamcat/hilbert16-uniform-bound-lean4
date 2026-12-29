import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawOfListLaw
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
/-! # The law of a list as the record of the calculus

The operations of the calculus act on one chart and its finite requests (`04-calculus.tex:223–241,407–432`): a
polynomial or a monomial of the members of a list is answered by the answers of the list, at the same angles. So the
record which the operations need is the law of the list (`FiniteListLaw`) over a served chart whose rooms are served
below one ceiling of the angles, with a regime of the frame and the frame among the members (`ListedLaw`, defined with
the records of the list below the joint law). It gives the joint law (`ListedLaw.jointLaw`), and it passes to a
polynomial and to a monomial of the members (`Hilbert16.CleanRoom.Calculus.ListedLawRules`). So the polynomial law and
the monomial law hold as soon as a joint law comes with the law of its list (`polynomialLaw_of_listed`,
`monomialLaw_of_listed`).
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,223–241,245–354,407–432`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The law of a list gives the joint law of the list. -/
theorem ListedLaw.jointLaw {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) : JointLaw C Y := by
  obtain ⟨V, near, order, law, one, ⟨regime⟩, c₀, core⟩ := h
  obtain ⟨G, shapes, ⟨S⟩⟩ := law.answered
  have coherence : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan := by
    rw [← core]
    exact law.coherent c₀
  have marks : TerminalMarksFree C.toPacketAtlas := core ▸ law.marks c₀
  obtain ⟨context, datum, level, _, _, admissions⟩ := S.frameDatum_exists_one_withWorkingAdmissions shapes c₀ core regime order coherence law.service one
    (roomServicePaths_of_marks law.reads.1 marks law.background_marks)
  exact law.jointLaw datum admissions level c₀

end Hilbert16.CleanRoom.JointGrowth

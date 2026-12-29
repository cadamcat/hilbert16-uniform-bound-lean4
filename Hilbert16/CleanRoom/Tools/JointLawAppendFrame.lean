import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSourceLosses
/-! # Appending a polynomial to joint frame estimates -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.CleanRoom

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {R O : PacketRequest m n k b} {ι : Type}

/-- The selected bounds use the canonical source cuts for every raw and
background transition of their working request.
Source: 03-separation.tex:132–147; 04-calculus.tex:141–158,291–313. -/
def CanonicalSourceCuts {K : PacketCore Tag F n b} {U : PacketRequest m n k b}
    {T : ControlledPacketTests F b U ι} {E : ∀ i, PacketEvaluation K (T.test i)}
    (B : DifferentiatedPacketBounds T E) : Prop :=
  (∀ t ht, (B.transition t ht).truncation =
    sourcePrefixTruncation K.tree t.sign t.band t.prefixValues t.budget) ∧
  ∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
    sourcePrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget

end Hilbert16.CleanRoom.JointGrowth

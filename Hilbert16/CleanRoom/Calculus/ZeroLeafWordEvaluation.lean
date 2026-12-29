import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.WeakenSame
/-! # Evaluation of the word packets at the original controls

Compose the evaluation preparations before applying them to a test. The requested word labels are
then evaluated on an overlay of the working request, with its original numerical controls and
ordinary room. Coverage of the original evaluation gives coverage of the requested word labels.
Source: `04-calculus.tex:46–77,95–127,245–313,356–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The word evaluation covers a requested label one band deeper on the preceding fringe. -/
theorem word_label_covered_on_fringe {Q : PacketCore Tag F n b}
    {T : PacketTest F n b R} (e : PacketEvaluation Q T) {sign : Bool} {p : Fin m}
    (hp : p.val + 1 < m) {α : Space (p.val + 1)}
    (label : (sign, (⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ : PacketLabel m)) ∈ R.labels)
    {z : ℂ} (fringe : z ∈ (T.geometry.room sign p).fringe)
    (cover : T.CoverAt e.domain e.backgroundRawDomain z) :
    z ∈ e.domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ :=
  cover.1 _ _ (Or.inl ⟨⟨p.val + 1, hp⟩, α, rfl, label,
    (SourceAlgebra.fringe_subset_next_belowSide T.geometry hp fringe).1⟩)

end Hilbert16.CleanRoom.Cleanup

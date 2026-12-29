import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
/-! # From the derivative packets to the given packet at a common point

The derivative packets of the words keep the band logarithms of the packet, since every derivative step restricts the
packet. So an evaluation of a derivative packet and an evaluation of the packet with the same lift of a band and the
same input at a point of both rooms have the same band logarithms there; and when the zero-prefix functions of the
derivative packet of a word are the word jets of those of the packet, the zero-prefix raw of the band of the first is
the word jet of the zero-prefix raw of the second there. Paths with the same reference logarithms have the same rates.
Source: `03-separation.tex:78–86,106–109`; `04-calculus.tex:93–100,356–402,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An evaluation of a packet with the band logarithms of another and an evaluation of the other with the same lift of a
band and the same input at a point of the rooms of that band of both tests have the same band logarithms there. -/
theorem logarithm_eq_of_same_input_of_logarithm {C C' : PacketCore Tag F n b} (hlog : C'.logarithm = C.logarithm)
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C' T') (sign : Bool) (j : Fin m)
    (lift : E.lift sign j = E'.lift sign j) {z : ℂ} (input : T.input z = T'.input z)
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T'.geometry.room sign j).domain) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (T'.geometry.determination sign j).logarithm l z := by
  rw [← E.logarithm_identity sign j l z hz, ← E'.logarithm_identity sign j l z hz',
    evaluation_jet_eq_germJet _ hz, evaluation_jet_eq_germJet _ hz', E.logarithm_lift, E'.logarithm_lift, lift, input,
    hlog]

/-- Paths with the same reference logarithms have the same rates. -/
theorem rate_eq_of_samePacketPath {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : SamePacketPath T T') (i : Fin m) (u : ℝ) : T.path.rate i u = T'.path.rate i u := by
  unfold FreePath.rate
  rw [h.2.1]

end Hilbert16.CleanRoom

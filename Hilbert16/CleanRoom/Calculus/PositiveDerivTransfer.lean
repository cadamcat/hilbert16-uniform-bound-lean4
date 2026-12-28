import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Cleanup.PositiveZeroPrefixDerivatives
import Hilbert16.Blueprint.FlagCalculus.Cleanup.ZeroPrefixDerivativeIdentity
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveInsideTransfer
/-! # From the derivative packets to the given packet at a common point

The derivative packets of the words keep the band logarithms of the packet, since every derivative step restricts the
packet. So an evaluation of a derivative packet and an evaluation of the packet with the same lift of a band and the
same input at a point of both rooms have the same band logarithms there; and when the zero-prefix functions of the
derivative packet of a word are the word jets of those of the packet, the zero-prefix raw of the band of the first is
the word jet of the zero-prefix raw of the second there. Paths with the same reference logarithms have the same rates.
Source: `03-separation.tex:78–86,106–109`; `04-calculus.tex:93–100,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The derivative packets of the words keep the band logarithms of the packet. -/
theorem _root_.Hilbert16.Blueprint.PositiveZeroPrefixDerivatives.logarithm_eq {C : PacketCore Tag F n b}
    (Z : PositiveZeroPrefixDerivatives C) (word : List (ComplexDerivativeSlot (n + k))) :
    (Z.packet word).logarithm = C.logarithm := by
  induction word with
  | nil => rw [Z.empty]
  | cons slot word ih =>
    obtain ⟨_, I, h⟩ := Z.step word slot
    rw [h, I.restriction.logarithm, ih]

#print axioms Hilbert16.Blueprint.PositiveZeroPrefixDerivatives.logarithm_eq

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

#print axioms logarithm_eq_of_same_input_of_logarithm

/-- Under the identity of the zero-prefix functions along a word, the jet of the zero-prefix function of a band of the
derivative packet at a lifted point is the word jet of that of the packet. -/
theorem germJet_of_zeroPrefixIdentity {C C' : PacketCore Tag F n b} {word : List (ComplexDerivativeSlot (n + k))}
    (hid : ZeroPrefixDerivativeIdentity C C' word) (sign : Bool) (j : Fin m) {t : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (C'.raw sign ⟨j.castSucc, 0⟩) t x) :
    germJet (C'.raw sign ⟨j.castSucc, 0⟩) t x [] = germJet (C.raw sign ⟨j.castSucc, 0⟩) t x word := by
  obtain ⟨W, r', _, hxW, _, htag, hW', heq⟩ := hid.local_identity sign j r.representative x r.contains
  let r'' : RepresentativeAt (C.raw sign ⟨j.castSucc, 0⟩) t x := ⟨r', hW' hxW, htag.trans r.same_lift⟩
  rw [germJet_eq r, germJet_eq r'']
  exact heq hxW

#print axioms germJet_of_zeroPrefixIdentity

/-- An evaluation of the derivative packet of a word and an evaluation of the packet with the same lift of a band and
the same input at a point of both zero-prefix domains of that band: the zero-prefix raw of the first is the word jet of
the zero-prefix raw of the second there. -/
theorem raw_jet_eq_of_zeroPrefixIdentity {C C' : PacketCore Tag F n b} {word : List (ComplexDerivativeSlot (n + k))}
    (hid : ZeroPrefixDerivativeIdentity C C' word) {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (E : PacketEvaluation C T) (E' : PacketEvaluation C' T') (sign : Bool) (j : Fin m)
    (lift : E'.lift sign j = E.lift sign j) {z : ℂ} (input : T'.input z = T.input z)
    (hz : z ∈ E.domain sign ⟨j.castSucc, 0⟩) (hz' : z ∈ E'.domain sign ⟨j.castSucc, 0⟩) :
    (E'.raw sign ⟨j.castSucc, 0⟩).jet [] z = (E.raw sign ⟨j.castSucc, 0⟩).jet word z := by
  obtain ⟨r⟩ := evaluation_rep (E'.raw sign ⟨j.castSucc, 0⟩) hz'
  rw [evaluation_jet_eq_germJet _ hz', evaluation_jet_eq_germJet _ hz, E'.raw_lift, E.raw_lift, lift, input]
  rw [E'.raw_lift, lift, input] at r
  exact germJet_of_zeroPrefixIdentity hid sign j r

#print axioms raw_jet_eq_of_zeroPrefixIdentity

/-- Paths with the same reference logarithms have the same rates. -/
theorem rate_eq_of_samePacketPath {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : SamePacketPath T T') (i : Fin m) (u : ℝ) : T.path.rate i u = T'.path.rate i u := by
  unfold FreePath.rate
  rw [h.2.1]

#print axioms rate_eq_of_samePacketPath

end Hilbert16.CleanRoom

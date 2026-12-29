import Hilbert16.Blueprint.PacketData
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OtherSign
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ServedBandReads
/-! # The common analytic functions on the first wedge

The two raw evaluations have the same central germ wherever their
domains overlap. This identifies every jet, including at the real
line. The root backgrounds also give a single logarithmic coordinate.
Source: `03-separation.tex:115–147,270–284`,
`04-calculus.tex:95–109,141–158,356–402,561–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {s : Bool} {j node : Fin m} {z : ℂ}

def wedgeSign (z : ℂ) : Bool := if 0 ≤ z.im then true else false

theorem wedgeSign_height (z : ℂ) : 0 ≤ signedHeight (wedgeSign z) z := by
  unfold wedgeSign
  split <;> simp [signedHeight, lateralSign] <;> linarith

theorem rootJet_eq (E : PacketEvaluation C T) (first : j.val = 0)
    (read : z ∈ E.domain true ⟨j.castSucc, 0⟩) (read' : z ∈ E.domain false ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw true ⟨j.castSucc, 0⟩).jet w z = (E.raw false ⟨j.castSucc, 0⟩).jet w z := by
  obtain ⟨r⟩ := exists_representative (E.raw true ⟨j.castSucc, 0⟩) read
  obtain ⟨r'⟩ := exists_representative (E.raw false ⟨j.castSucc, 0⟩) read'
  rw [evaluation_jet _ read r, evaluation_jet _ read' r']
  have lift := (E.raw_lift true j 0).trans (first_lift E.flagAtoms.toPacketFlagEvaluation true false first)
  have lift' := E.raw_lift false j 0
  revert r r'
  rw [lift, lift']
  intro r r'
  exact (jet_congr (root_signs_at C.toPacketAtlas (α := ⟨j.castSucc, 0⟩) (Fin.ext first) r r') w).eq_of_nhds

end Hilbert16.CleanRoom.Route

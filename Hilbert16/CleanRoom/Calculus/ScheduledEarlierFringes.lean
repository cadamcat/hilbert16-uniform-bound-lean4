import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.ScheduledGapCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RawLogarithms
/-! # Restriction to earlier fringes

The gap induction at level p can use a pointwise restriction of
the transition estimates. Fringes of different bands are disjoint,
so no negative child at p or later occurs under that restriction.
Source: `02-flags.tex:581–630`, `03-separation.tex:115–172`,
`04-calculus.tex:494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open JointGrowth.ReserveDraft.PreparedListAnswerData

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p j l : Fin m} {s t : Bool} {lead : ℝ} {z : ℂ}

theorem fringeSign {T : PacketTest F n b W} (hit : z ∈ (T.geometry.room s j).fringe) :
    wedgeSign z = s := by
  apply wedgeSign_of_pos
  obtain ⟨pos, small⟩ := (T.geometry.room s j).collar_small _ hit.1.1
  linarith [hit.2.1]

theorem fringe_order {T : PacketTest F n b W} (first : z ∈ (T.geometry.room s j).fringe)
    (other : z ∈ (T.geometry.room t l).fringe) : l ≤ j := by
  have eq := (fringeSign (T := T) first).symm.trans (fringeSign (T := T) other)
  subst t
  by_contra! before
  have next : j.val + 1 < m := by omega
  let q : Fin m := ⟨j.val + 1, next⟩
  have high : signedHeight s z < (T.geometry.room s q).good z.re - (T.geometry.room s q).collarWidth z.re :=
    SourceAlgebra.fringe_height_lt_next_good T.geometry next first
  have le : q ≤ l := Fin.le_def.mpr before
  rcases le.eq_or_lt with same|strict
  · rw [same] at high
    exact (not_lt_of_ge high.le) other.2.1
  have past := T.geometry.commonStart_lt_of_mem_room first.1
  have spread := collar_edges_separated T.geometry s past strict
  have width := (T.geometry.room s q).collar_positive z.re (by rwa [T.geometry.common_start])
  linarith [other.2.1]

def earlierFringes (O : FlagPacketResponse A seed) (p : Fin m) (lead : ℝ) (i : ι) (z : ℂ) : Prop :=
  lead ≤ familyLead A i z ∧ ∀ s j, z ∈ ((O.family.test i).geometry.room s j).fringe → j < p

theorem earlierGaps (gaps : ZeroPrefixGapsOn R O (earlierFringes O p lead))
    {w} (hw : w ∈ R.derivatives) : JetGapsBelow O w lead p.val := by
  obtain ⟨M, c, H, pos, rate, named, read⟩ := gaps
  refine ⟨M, c, H, pos, rate, named, ?_⟩
  intro i s j before z hit target late
  exact read w hw i s j z hit target
    ⟨late, fun t l other => lt_of_le_of_lt (fringe_order (T := O.family.test i) hit other) before⟩

#print axioms fringe_order
#print axioms earlierGaps

end Hilbert16.CleanRoom.Route

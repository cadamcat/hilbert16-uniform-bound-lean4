import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.GraphEnteringLoss
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Hilbert16.Blueprint.FlagCalculus.CompatibleContourProofs
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Mathlib.Analysis.Calculus.SmoothSeries
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Calculus.RetentionDatumSwap
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
/-! # Reference backgrounds in a graph response -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι}

private theorem controlled_background_at_real {N : ℕ} (B : ControlledBackground N) (t : ℝ)
    (inside : (t : ℂ) ∈ B.domain) : B.value t = B.reference t := by
  have taylor : realTaylor N B.reference t 0 = B.reference t := by
    rw [realTaylor, Finset.sum_eq_single 0]
    · simp [realJet]
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  have bound : ‖B.value t - B.reference t‖ ≤ 0 := by
    simpa [realJet, taylor, pow_succ] using B.comparison 0 (Nat.zero_le N) t 0 (by simpa using inside)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

/-- At a real column of a band the Taylor background reads the reference background.
Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,141–158`. -/
theorem seed_referenceBackground_eq_jet (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (i : ι) (sign : Bool) (j l : Fin m) (t : ℝ)
    (inRoom : (t : ℂ) ∈ ((A.test i).geometry.room sign j).domain) :
    ((A.test i).path.referenceBackground t l : ℂ) = ((seed i).background sign j l).jet [] t := by
  let B := A.backgroundControl i sign j l
  have dom : (t : ℂ) ∈ B.domain := A.background_domain i sign j l
    ⟨inRoom, (A.test i).cut_le_re_of_mem_room inRoom⟩
  calc
    _ = B.reference t := (A.background_reference i sign j l t).symm
    _ = B.value t := (controlled_background_at_real B t dom).symm
    _ = ((A.test i).geometry.determination sign j).background t l := A.background_value i sign j l inRoom
    _ = _ := ((seed i).background_identity sign j l t inRoom).symm

/-- On a strict forward real column in the packet room, the real seed mark forces
the reference background of the test to be the packet's actual real background.
Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,675–687,795–811`. -/
theorem seed_referenceBackground_of_real_mark
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) {i : ι} {t : ℝ}
    (past : (A.test i).workingAnchor - W.backstep < t)
    (inside : packetRealSourcePath (A.test i) t ∈ C.realDomain)
    (mark : (seed i).lift true C.firstBand = C.realLift (packetRealSourcePath (A.test i) t)) :
    (A.test i).path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath (A.test i) t) := by
  let T := A.test i
  have inRoom := T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true past
  have input := realPathInput_eq_of_domains T (T.room_ordinary_range inRoom).1
    (T.path_backstep.trans_lt past)
  funext l
  let y := packetRealSourcePath T t
  let r := C.realBackground y inside l
  let hit : RepresentativeAt (C.background true C.firstBand l)
      ((seed i).background true C.firstBand l).lift (T.input t) :=
    ⟨r.representative, input.symm ▸ r.contains,
      r.same_lift.trans (((seed i).background_lift true C.firstBand l).trans mark).symm⟩
  apply Complex.ofReal_injective
  calc
    _ = ((seed i).background true C.firstBand l).jet [] t :=
      seed_referenceBackground_eq_jet seed i true C.firstBand l t inRoom
    _ = (C.background true C.firstBand l).value r.representative (T.input t) :=
      Hilbert16.PacketCalculus.evaluation_jet_at_representative _ inRoom hit []
    _ = r.value := congrArg _ input
    _ = _ := C.realBackground_identity y inside l

section GraphSlot

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph S room branch} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {library : OldImplicitTailLibrary S tails basis}
  {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
  {Q : RealPacketField Tag F (n + q) (Fin.append b u)} {Z : PacketCore graph.Lift F n b}

end GraphSlot

end Hilbert16.CleanRoom

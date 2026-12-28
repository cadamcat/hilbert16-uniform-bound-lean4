import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomBranchWindowJets
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.SolvedVerticalFrameClass
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowHigherJetTrials
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Room
import Hilbert16.ExactZeroCharts.PacketRequestWitness
/-! # The vertical comparison on a fixed neighborhood

The ordinary interpolation trials and the range of the real branch
are chosen before the Taylor order. The old chart supplies its fixed
ceiling. At the requested order only the jet counts, the lead and
the side weight have to be chosen.
Source: `03-separation.tex:91–112,142–147`,
`04-calculus.tex:46–77,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint JointGrowth SheetGraph

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {near : Set (ComplexSpace (n + q))}

theorem WideSquare.commonVertical (X : WideSquare S V.toWideChart)
    (fixed : CommonFrameRooms V near) (points : X.square.CommonPointReads)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem) :
    ∃ (cap : Fin m → ℝ) (U : Set (Space n)), (∀ j, 0 < cap j) ∧ IsOpen U ∧ b ∈ U ∧
      ∀ T keep K : ℕ, max 24 T ≤ keep → V.order ≤ keep → ∃ (jets : ℕ) (lead : ℝ), 0 ≤ lead ∧
      ∀ base : PacketRequest m n k b, base.taylorOrder = T →
        ∀ Q : PacketRequest m (n + q) k (Fin.append b u), (roomOldRequest base).SameBeforeCeiling Q →
          (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          ∃ side : ℝ, BranchWindowJetsIn X room B V.mark V.power Q keep K U side jets lead := by
  obtain ⟨real, _, ray, cap, pos, through⟩ := fixed
  let old := concentricRoom (Fin.append b u) one_pos
  have inside : Blueprint.complexify (Fin.append b u) ∈ old.larger :=
    old.closure_inside (subset_closure old.contains_germ)
  obtain ⟨N₂, openN₂, inN₂, trialsS⟩ := exists_windowHigherJetTargetTrials V.chart
    (real.opened.inter real.opened) ⟨real.contains, real.contains⟩ old.larger_open inside
  obtain ⟨N₃, openN₃, inN₃, trialsG⟩ := exists_windowHigherJetTargetTrials V.chart
    real.opened real.contains old.larger_open inside
  obtain ⟨ρ, ρ0, ball₂⟩ := Metric.isOpen_iff.mp (openN₂.inter openN₃) _ ⟨inN₂, inN₃⟩
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨U, openU, inU, branches⟩ := points.branch S.contextData.regime X.level_nonneg region room B ρ0
  refine ⟨cap, U ∩ ball b ρ, pos, openU.inter isOpen_ball, ⟨inU, mem_ball_self ρ0⟩, ?_⟩
  intro T keep K taylor raised
  obtain ⟨jets₂, branch⟩ := branches (higherOrder keep K + 2)
  obtain ⟨jets, serve⟩ := through keep
  let probe : PacketRequest m n k b :=
    { (ExactZeroCharts.packet_request_nonempty m n k b).some with taylorOrder := T }
  let requested := roomOldRequest (q := q) (u := u) probe
  let selected := { requested with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := pos }
  obtain ⟨lead, lead0, atClass⟩ := serve V.power V.room le_rfl selected (Nat.zero_le _) taylor (fun _ => le_rfl)
  refine ⟨max (max (max jets jets₂) (higherOrder keep K + 2)) jets,
    max (max lead lead) lead + 6, by linarith [le_max_right (max lead lead) lead], ?_⟩
  intro base baseOrder Q sameQ caps
  have taylorBase : max 24 base.taylorOrder = max 24 probe.taylorOrder := by simp [probe, baseOrder]
  have sameBase : selected.SameBeforeCeiling (roomOldRequest (q := q) (u := u) base) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, taylorBase, rfl, rfl, rfl, rfl, rfl⟩
  have same := sameBase.trans sameQ
  obtain ⟨side, paid⟩ := atClass Q same caps
  have taylorQ : Q.taylorOrder ≤ keep := by rw [same.taylorOrder]; exact taylor
  have insideQ : old.larger ⊆ Q.ordinary.larger := by rw [same.ordinary]; exact subset_rfl
  exact exists_branchWindowJets_led X S.contextData.regime room B lead0
    (WindowServesRequestAt.raise (WindowServesStartsAt.requestAt (WindowServesRoomsAt.startsAt paid)) raised)
    taylorQ insideQ trialsS trialsG ρ0 ball₂ keep K (Nat.le_succ _) branch

#print axioms WideSquare.commonVertical

end Hilbert16.CleanRoom

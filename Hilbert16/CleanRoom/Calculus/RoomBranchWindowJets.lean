import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFrameOrder
import Hilbert16.CleanRoom.Calculus.WindowHigherJetTrials
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # Vertical branch estimates on a working request class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Extra background jets of a trial can be forgotten when serving it. -/
theorem WindowServesRequestAt.raise {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order order' : ℕ}
    {power : ℝ} {near : Set (ComplexSpace n)} {jets : ℕ} {Q : PacketRequest m n k b} {side lead : ℝ}
    (serve : WindowServesRequestAt C mark order power near jets Q side lead) (orders : order ≤ order') :
    WindowServesRequestAt C mark order' power near jets Q side lead := by
  intro n₁ b₁ R ι A sides joins jet taylor back angular explicit inner less powers near' X held fit
  obtain ⟨far, common, admits⟩ :=
    serve A sides joins jet taylor back angular explicit inner less powers (X.weakenOrder orders) held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S⟩ := admits κ index ready
  exact ⟨{ S with }⟩

end JointGrowth

open JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- An old chart's service on one working class gives its vertical branch
jets in a common room, with the jet budget and lead fixed before the backstep
and angles of the actual request. The lead is measured from the physical cut.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,95–127,663–709,729–786,927–1004`. -/
theorem exists_roomBranchWindowJets_of_frameClass {S : RealSquarePacketSystem P} {W : WideChart S.context}
    (X : WideSquare S W) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} {near roomC : Set (ComplexSpace (n + q))} {depth : RayDepth W.chart}
    {jets : ℕ} {Q₀ : PacketRequest m (n + q) k (Fin.append b u)}
    (serve : WindowServesRoomsWith W.chart mark order power near depth jets Q₀)
    (openNear : IsOpen near) (inNear : complexify (Fin.append b u) ∈ near)
    (openRoom : IsOpen roomC) (inRoom : complexify (Fin.append b u) ∈ roomC)
    (inside : roomC ⊆ Q₀.ordinary.larger) (taylor : Q₀.taylorOrder ≤ order')
    (raised : order ≤ order') (keep K : ℕ) (orders : order' ≤ keep + 1) :
    ∃ (V : Set (Space n)) (jets' : ℕ) (lead : ℝ), IsOpen V ∧ b ∈ V ∧ 0 ≤ lead ∧
      ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Q₀.SameBeforeCeiling Q →
        (∀ j, Q.maximumJoinEpsilon j ≤ Q₀.maximumJoinEpsilon j) →
        ∃ side : ℝ, BranchWindowJetsIn X room B mark power Q keep K V side jets' lead := by
  obtain ⟨N₂, openN₂, inN₂, trialsS⟩ := exists_windowHigherJetTargetTrials W.chart
    (openNear.inter openNear) ⟨inNear, inNear⟩ openRoom inRoom
  obtain ⟨N₃, openN₃, inN₃, trialsG⟩ := exists_windowHigherJetTargetTrials W.chart openNear inNear openRoom inRoom
  obtain ⟨ρ, ρ0, ball₂⟩ := Metric.isOpen_iff.mp (openN₂.inter openN₃) _ ⟨inN₂, inN₃⟩
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨V, jets₂, openV, inV, branch⟩ :=
    X.square.branchTestJets X.reads anchors X.level_nonneg region room B (higherOrder keep K + 2) ρ0
  obtain ⟨lead, lead0, atClass⟩ := serve
  refine ⟨V ∩ ball b ρ, max (max (max jets jets₂) (higherOrder keep K + 2)) jets, max (max lead lead) lead + 6, openV.inter isOpen_ball,
    ⟨inV, mem_ball_self ρ0⟩, by linarith [le_max_right (max lead lead) lead], ?_⟩
  intro Q same capped
  obtain ⟨side, paid⟩ := atClass Q same capped
  have taylorQ : Q.taylorOrder ≤ order' := by rw [same.taylorOrder]; exact taylor
  have insideQ : roomC ⊆ Q.ordinary.larger := by rw [same.ordinary]; exact inside
  exact exists_branchWindowJets_led X anchors room B lead0
    (WindowServesRequestAt.raise (WindowServesStartsAt.requestAt (WindowServesRoomsAt.startsAt paid)) raised)
    taylorQ insideQ trialsS trialsG ρ0 ball₂ keep K orders branch

#print axioms JointGrowth.WindowServesRequestAt.raise
#print axioms exists_roomBranchWindowJets_of_frameClass

end Hilbert16.CleanRoom

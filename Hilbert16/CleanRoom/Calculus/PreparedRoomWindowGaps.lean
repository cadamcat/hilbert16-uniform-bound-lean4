import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedProvisionalRoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomWindowGaps
import Hilbert16.CleanRoom.Calculus.SelectedRoomWindowReads
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Solved room gaps after restricting a prepared working cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

variable {G}

/-- Transfer a solved gap estimate at the reading cut to the same longer
family. The lead includes the reserve and one unit past the reading cut.
Source: `02-flags.tex:288–322,480–508`; `04-calculus.tex:40–77,795–812,927–1004`. -/
theorem WindowGapRead.of_preparedRestriction {σ : G.SheetRoom} {R : PacketRequest m n k b}
    {Qold : PacketRequest m (n + q) k (Fin.append b u)} {keep K : ℕ} {V : Set (Space n)}
    {reserve lead : ℝ} (nonnegative : 0 ≤ reserve) (lead0 : 0 ≤ lead) {ι : Type}
    {B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι}
    (read : G.WindowGapRead σ Qold keep K V (B.weaken (windowBackstep_refines R nonnegative) rfl) lead) :
    G.WindowGapRead σ Qold keep K V B (lead + reserve + 1) := by
  let fit := windowBackstep_refines R nonnegative
  let A := B.weaken fit rfl
  intro ordJets N M taylor two positive D₀ data
  obtain ⟨D, D0, jetBound⟩ := ordJets
  have jetsA : ∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j →
      ∀ e, 0 < e → e ≤ K → ∀ l,
        ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
          realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
            z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1) := by
    refine ⟨D, D0, fun i sign j z usable => ?_⟩
    exact jetBound i sign j z ⟨(B.test i).weaken_domain_subset fit usable.1, usable.2⟩
  obtain ⟨far, Cg, Kg, common, Cg0, Kg0, atFar⟩ := read jetsA taylor two positive D₀ data
  refine ⟨far, Cg, Kg, common, Cg0, Kg0, fun i sign j z usable upward target farther column inside background => ?_⟩
  change (B.test i).workingAnchor - (R.backstep + reserve) + (lead + reserve + 1) ≤ z.re at farther
  have past : (A.test i).workingAnchor - R.backstep < z.re := by
    change (B.test i).workingAnchor - R.backstep < z.re
    linarith
  have afterLead : (A.test i).workingAnchor - R.backstep + lead ≤ z.re := by
    change (B.test i).workingAnchor - R.backstep + lead ≤ z.re
    linarith
  have usableA : z ∈ usablePacketBand (A.test i) sign j :=
    ⟨(B.test i).mem_weaken_domain fit usable.1 past, usable.2⟩
  have targetA : ChartTarget σ.oldFree A far i z :=
    ⟨⟨past.le, target.1.2.1, target.1.2.2⟩, target.2⟩
  have columnA : BranchColumn W.chart G.room G.wide V (A.test i) z.re :=
    ⟨column.near, column.source, column.frame⟩
  exact atFar i sign j z usableA upward targetA afterLead columnA inside background

/-- At the provisional backstep, all inputs of the solved gap estimate
belong to the same chart request. -/
def RoomWindowGapsAtCut (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u))
    (keep K : ℕ) (cut : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
  ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
    side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
    (∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
    R.backstep = cut → R.backstep < Qold.backstep → G.RoomFamily σ A →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) → FloorAfterStarts A →
    RoomBox σ R V → G.WindowGapRead σ Qold keep K V A lead

/-- The selected reading family supplies the gap estimate over its own
prepared reference and terminal fringe. The reserve precedes the family. -/
def PreparedRoomWindowGapsAtCut (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u))
    (keep K : ℕ) (cut : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ)
    (lead reserve : ℝ) (nonnegative : 0 ≤ reserve) : Prop :=
  ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (P : PreparedBeforeData A reserve nonnegative),
    side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
    (∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ R.jetOrder → jets ≤ R.taylorOrder →
    R.backstep = cut → R.backstep + reserve < Qold.backstep → G.RoomFamily σ A →
    P.reference.InAngularRooms → (∀ i, (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower) →
    (∀ i sign (j : Fin m), j.val + 1 = m →
      ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe) →
    RoomBox σ R V → G.WindowGapRead σ Qold keep K V A lead

/-- The conditional gap service at a longer cut follows from the actual
prepared reading family at the shorter cut. -/
theorem PreparedRoomWindowGapsAtCut.onLonger {σ : G.SheetRoom}
    {Qold : PacketRequest m (n + q) k (Fin.append b u)} {keep K : ℕ} {cut : ℝ} (cut0 : 0 < cut)
    {V : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ} {lead reserve : ℝ}
    {nonnegative : 0 ≤ reserve} (lead0 : 0 ≤ lead)
    (read : G.PreparedRoomWindowGapsAtCut σ Qold keep K cut V side join jets lead reserve nonnegative) :
    G.RoomWindowGapsAtCut σ Qold keep K (cut + reserve) V side join jets (lead + reserve + 1) := by
  intro Q ι B sideQ joinQ joinOld jet taylor eq short family explicit floor roomFit
  let R : PacketRequest m n k b := { Q with backstep := cut, backstep_positive := cut0 }
  have exactQ : R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative) = Q := by
    change { Q with backstep := cut + reserve, backstep_positive := _ } = Q
    cases Q
    simp_all
  revert B
  rw [← exactQ] at eq short
  generalize_proofs
  rw [← exactQ]
  intro B family explicit floor
  obtain ⟨P, same, room, _, _, fringe⟩ := family.preparedWindowRestriction R nonnegative B explicit floor
  have angular : P.reference.InAngularRooms := by
    rw [same]
    exact family.angular
  have powers (i : ι) : (P.reference.test i).geometry.sidePower =
      ((B.weaken (windowBackstep_refines R nonnegative) rfl).test i).geometry.sidePower := by
    rw [same]
    rfl
  have terminal (i : ι) (sign : Bool) (j : Fin m) (_ : j.val + 1 = m) :
      (((B.weaken (windowBackstep_refines R nonnegative) rfl).test i).geometry.room sign j).fringe ⊆
        ((P.reference.test i).geometry.room sign j).fringe := by
    rw [same]
    exact fringe i sign j
  exact WindowGapRead.of_preparedRestriction nonnegative lead0
    (read _ P sideQ joinQ joinOld jet taylor rfl short room angular powers terminal roomFit)

#print axioms WindowGapRead.of_preparedRestriction
#print axioms PreparedRoomWindowGapsAtCut.onLonger

end SheetGraph

end Hilbert16.CleanRoom

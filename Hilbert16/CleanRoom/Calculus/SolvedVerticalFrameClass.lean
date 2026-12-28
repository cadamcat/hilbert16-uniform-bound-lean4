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
import Hilbert16.CleanRoom.Calculus.BranchWindowJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClasses
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomBranchWindowJets
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
/-! # Vertical branch jets from the selected old frame class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth SheetGraph

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
  {S : RealSquarePacketSystem P} {W : WideChart S.context}

/-- At a fixed Taylor order, the old requests of solved gaps have one
working class. Its vertical estimates can select the common angle ceiling,
room and lead before the solved request chooses its angles and backstep.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem exists_roomBranchWindowJets_of_nativeFrameClasses (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order order' : ℕ} {power : ℝ} {depth : RayDepth W.chart}
    (frames : NativeWindowFrameClasses W mark order power depth) (T keep K : ℕ)
    (taylor : max 24 T ≤ order') (raised : order ≤ order') (orders : order' ≤ keep + 1) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (V : Set (Space n)) (jets : ℕ) (lead : ℝ),
      IsOpen V ∧ b ∈ V ∧ 0 ≤ lead ∧ ∀ base : PacketRequest m n k b, base.taylorOrder = T →
        ∀ Q : PacketRequest m (n + q) k (Fin.append b u), (roomOldRequest base).SameBeforeCeiling Q →
          (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          ∃ side : ℝ, BranchWindowJetsIn X room B mark power Q keep K V side jets lead := by
  let probe : PacketRequest m n k b :=
    { (ExactZeroCharts.packet_request_nonempty m n k b).some with taylorOrder := T }
  let requested := roomOldRequest (q := q) (u := u) probe
  obtain ⟨selected, near, _, same, opened, germ, serving⟩ := frames requested
  have taylorOrder : selected.taylorOrder ≤ order' := by
    rw [same.taylorOrder]
    exact taylor
  have inside : complexify (Fin.append b u) ∈ selected.ordinary.larger :=
    selected.ordinary.closure_inside (subset_closure selected.ordinary.contains_germ)
  obtain ⟨V, jets, lead, openV, inV, lead0, vertical⟩ :=
    exists_roomBranchWindowJets_of_frameClass X anchors room B serving opened germ
      selected.ordinary.larger_open inside Subset.rfl taylorOrder raised keep K orders
  refine ⟨selected.maximumJoinEpsilon, selected.maximumJoinEpsilon_positive, V, jets, lead, openV, inV, lead0, ?_⟩
  intro base baseOrder Q sameQ caps
  have taylorBase : max 24 base.taylorOrder = max 24 probe.taylorOrder := by
    simp [probe, baseOrder]
  have sameBase : requested.SameBeforeCeiling (roomOldRequest (q := q) (u := u) base) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, taylorBase, rfl, rfl, rfl, rfl, rfl⟩
  exact vertical Q (same.symm.trans (sameBase.trans sameQ)) caps

#print axioms exists_roomBranchWindowJets_of_nativeFrameClasses

end Hilbert16.CleanRoom

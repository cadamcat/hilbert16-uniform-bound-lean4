import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAngleFit
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Common numerical controls for finitely many reserved analytic replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {m n k : ℕ} {b : Space n}

/-- A finite collection of settled requests in one class, at one physical
backstep, has common numerical controls at the retained joins of that class.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,795–855`. -/
theorem exists_common_settledControls {Key : Type} (keys : Finset Key) (O : PacketRequest m n k b)
    (settled : Key → PacketRequest m n k b)
    (same : ∀ i ∈ keys, O.SameBeforeCeiling (settled i))
    (later : ∀ i ∈ keys, LaterRequestExtension O (settled i))
    (backstep : ∀ i ∈ keys, (settled i).backstep = O.backstep) :
    ∃ common : PacketRequest m n k b, O.SameBeforeCeiling common ∧ LaterRequestExtension O common ∧
      common.backstep = O.backstep ∧ ∀ i ∈ keys, ControlsIn (settled i) common := by
  classical
  let sides := insert O.minimumSideWeight (keys.image fun i => (settled i).minimumSideWeight)
  let side := sides.max' ⟨_, Finset.mem_insert_self _ _⟩
  have sideLe : O.minimumSideWeight ≤ side := Finset.le_max' sides _ (Finset.mem_insert_self _ _)
  let angles (j : Fin m) := insert (O.maximumJoinEpsilon j) (keys.image fun i => (settled i).maximumJoinEpsilon j)
  let angle (j : Fin m) := (angles j).min' ⟨_, Finset.mem_insert_self _ _⟩
  have angleLe (j : Fin m) : angle j ≤ O.maximumJoinEpsilon j :=
    Finset.min'_le (angles j) _ (Finset.mem_insert_self _ _)
  have angle0 (j : Fin m) : 0 < angle j := by
    have mem : angle j ∈ angles j := Finset.min'_mem (angles j) _
    rcases Finset.mem_insert.mp mem with base | native
    · exact base ▸ O.maximumJoinEpsilon_positive j
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp native
      exact eq ▸ (settled i).maximumJoinEpsilon_positive j
  have held (j : Fin m) (hj : j ∈ O.retainedJoins) : O.maximumJoinEpsilon j ≤ angle j := by
    apply Finset.le_min'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | native
    · exact le_rfl
    · obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp native
      exact (later i member).2.1 j hj
  let common : PacketRequest m n k b :=
    { O with
      minimumSideWeight := side
      minimumSideWeight_positive := O.minimumSideWeight_positive.trans_le sideLe
      maximumJoinEpsilon := angle
      maximumJoinEpsilon_positive := angle0 }
  refine ⟨common, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, ?_⟩
  · refine ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, sideLe, angleLe, fun _ h => h, subset_rfl,
      le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, held,
      fun _ h => h, le_rfl, le_rfl, ?_, fun _ h _ => h⟩
    intro _ old new
    exact (new old).elim
  · intro i member
    have sameI := same i member
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [sameI.retainedJoins] using (show O.retainedJoins ⊆ O.retainedJoins from subset_rfl)
    · exact Finset.le_max' sides _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ member))
    · intro j
      exact Finset.min'_le (angles j) _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ member))
    · exact sameI.jetOrder.le
    · exact sameI.taylorOrder.le
    · exact (backstep i member).le
    · simpa only [sameI.ordinary] using (show O.ordinary.smaller ⊆ O.ordinary.smaller from subset_rfl)
    · simpa only [sameI.ordinary] using (show O.ordinary.larger ⊆ O.ordinary.larger from subset_rfl)

section Reads

variable {Tag : Type} {s : ℕ} {F : FlagSignature m k}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}

/-- Fix one request before choosing any of the finitely many reserved replies.
The selected reply may use its own output demands and its own operand probes.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,795–855`. -/
theorem exists_common_preparedAnalyticOperandReads {Case : Type} (cases : Finset Case)
    (H : RegularOperation A B) (V : ServedChart C) (O : PacketRequest m n k b)
    (demand : Case → PacketRequest m n k b) {U : Set (ComplexSpace n)} {reserve : ℝ}
    {reserve0 : 0 ≤ reserve} {backstepSlack : ℝ}
    (read : ∀ i ∈ cases, ∃ settled : PacketRequest m n k b,
      O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧ settled.backstep = O.backstep ∧
      ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep + backstepSlack →
        PreparedAnalyticOperandReads H V W (demand i) U reserve reserve0) :
    ∃ common : PacketRequest m n k b, O.SameBeforeCeiling common ∧ LaterRequestExtension O common ∧
      common.backstep = O.backstep ∧
      ∀ i ∈ cases, ∀ W : PacketRequest m n k b, ControlsIn common W →
        W.backstep ≤ O.backstep + backstepSlack → PreparedAnalyticOperandReads H V W (demand i) U reserve reserve0 := by
  classical
  choose settled same later backstep ready using fun i : cases => read i.val i.property
  obtain ⟨common, shape, extension, back, controls⟩ :=
    exists_common_settledControls Finset.univ O settled
      (fun i _ => same i) (fun i _ => later i) (fun i _ => backstep i)
  refine ⟨common, shape, extension, back, fun i member W payment within => ?_⟩
  let selected : cases := ⟨i, member⟩
  exact @ready selected W ((controls selected (Finset.mem_univ _)).trans payment) within

end Reads

#print axioms exists_common_settledControls
#print axioms exists_common_preparedAnalyticOperandReads

end Hilbert16.CleanRoom.PositiveAnalytic

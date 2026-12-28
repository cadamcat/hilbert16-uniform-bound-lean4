import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedSheetCleanupRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common schedule of the cleaned sheet replies

A finite set of old positive operands chooses its classes, angle budget
and time allowance before the controlled family. Each answer reads the
same angle at the marked sheet points.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open Set Metric
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

private theorem select_sheetCleanupBatchWith {κ : Type} [Fintype κ] {Key : Type}
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    {region : Key → Set (ComplexSpace n)}
    {fits : κ → Key → PacketRequest m n k b → PacketRequest m n k b → Prop}
    (native : ∀ i, SelectedBoundedPreparedRepliesWith (D i) (supply i) mark region (fits i))
    (cuts : κ → List (TransitionRequest m)) (words : ℕ) :
    ∃ (needed : ℕ) (lead : κ → ℝ) (step : ℝ), 0 ≤ step ∧ (∀ i, 0 ≤ lead i ∧ lead i ≤ step) ∧
      ∀ order : ℕ, needed ≤ order →
        ∃ (key : κ → Key) (bound : κ → ℕ) (cap : Fin m → ℝ) (radius : ℝ),
          (∀ i, IsOpen (region (key i)) ∧
            ball (complexify b) radius ⊆ region (key i)) ∧ 0 < radius ∧ (∀ j, 0 < cap j) ∧
          ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
            (∀ j, 4 * angles j ≤ cap j) →
            ∃ Q : κ → PacketRequest m n k b, ∀ i,
              let request := sheetCleanupRequest (k := k) b (cuts i) words order backstep
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (positive j))
              let W := ((D i).plan (Q i)).working
              request.Refines W ∧ fits i (key i) (Q i) W ∧ W.jetOrder ≤ bound i ∧ W.taylorOrder ≤ bound i ∧
                (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧ backstep ≤ W.backstep ∧
                RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  classical
  choose need lead lead0 select using fun i =>
    SelectedBoundedPreparedRepliesWith.select_sheetCleanup (native i) (cuts i) words
  let needed := Finset.univ.sup need
  let step := ∑ i, lead i
  have step0 : 0 ≤ step := Finset.sum_nonneg fun i _ => lead0 i
  have stepLe (i : κ) : lead i ≤ step :=
    Finset.single_le_sum (f := lead) (fun j _ => lead0 j) (Finset.mem_univ i)
  refine ⟨needed, lead, step, step0, fun i => ⟨lead0 i, stepLe i⟩, fun order enough => ?_⟩
  have order_i (i : κ) : need i ≤ order := (Finset.le_sup (Finset.mem_univ i)).trans enough
  choose key bound caps opened germ caps0 read using fun i => select i order (order_i i)
  choose cap cap0 capped using fun j : Fin m => exists_pos_le_of_finite (fun i => caps i j) (fun i => caps0 i j)
  choose radii radii0 radiiFit using fun i => Metric.isOpen_iff.mp (opened i) _ (germ i)
  obtain ⟨radius, radius0, radiusLe⟩ := exists_pos_le_of_finite radii radii0
  refine ⟨key, bound, cap, radius, fun i => ⟨opened i, (ball_subset_ball (radiusLe i)).trans (radiiFit i)⟩,
    radius0, cap0, fun backstep angles positive anglesLe => ?_⟩
  have positive' (j : Fin m) : 0 < 4 * angles j := mul_pos (by norm_num) (positive j)
  choose Q paid using fun i => read i backstep positive' (fun j => (anglesLe j).trans (capped j i))
  exact ⟨Q, paid⟩

/-- Take the common radius and all the service classes before the
angles and backstep of the old working family. -/
theorem select_sheetCleanupBatch {κ : Type} [Fintype κ]
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInClasses (D i) (supply i) mark)
    (cuts : κ → List (TransitionRequest m)) (words : ℕ) :
    ∃ (needed : ℕ) (lead : κ → ℝ) (step : ℝ), 0 ≤ step ∧ (∀ i, 0 ≤ lead i ∧ lead i ≤ step) ∧
      ∀ order : ℕ, needed ≤ order →
        ∃ (key : κ → PacketRequest m n k b) (bound : κ → ℕ) (cap : Fin m → ℝ) (radius : ℝ),
          (∀ i, IsOpen (key i).ordinary.larger ∧
            ball (complexify b) radius ⊆ (key i).ordinary.larger) ∧ 0 < radius ∧ (∀ j, 0 < cap j) ∧
          ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
            (∀ j, 4 * angles j ≤ cap j) →
            ∃ Q : κ → PacketRequest m n k b, ∀ i,
              let request := sheetCleanupRequest (k := k) b (cuts i) words order backstep
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (positive j))
              let W := ((D i).plan (Q i)).working
              request.Refines W ∧ (key i).SameBeforeCeiling W ∧ W.jetOrder ≤ bound i ∧ W.taylorOrder ≤ bound i ∧
                (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧ backstep ≤ W.backstep ∧
                RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                  (sourceCleanupCut (K i) request) (lead i) :=
  select_sheetCleanupBatchWith K D supply
    (region := fun key : PacketRequest m n k b => key.ordinary.larger)
    (fits := fun _ key _ W => key.SameBeforeCeiling W) native cuts words

/-- Sum the individual class reserve bounds before selecting the
angle and backstep of the batch. The common padding covers every
actual cleanup plan.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,494–537,839–869`. -/
theorem select_sheetCleanupBatch_withReserve {κ : Type} [Fintype κ]
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInReservedClasses (D i) (supply i) mark)
    (cuts : κ → List (TransitionRequest m)) (words : ℕ) :
    ∃ (needed : ℕ) (lead : κ → ℝ) (step : ℝ), 0 ≤ step ∧ (∀ i, 0 ≤ lead i ∧ lead i ≤ step) ∧
      ∀ order : ℕ, needed ≤ order →
        ∃ (key : κ → PacketRequest m n k b) (bound : κ → ℕ) (cap : Fin m → ℝ) (radius padding : ℝ),
          (∀ i, IsOpen (key i).ordinary.larger ∧
            ball (complexify b) radius ⊆ (key i).ordinary.larger) ∧ 0 < radius ∧ (∀ j, 0 < cap j) ∧
          0 ≤ padding ∧
          ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
            (∀ j, 4 * angles j ≤ cap j) →
            ∃ Q : κ → PacketRequest m n k b, ∀ i,
              let request := sheetCleanupRequest (k := k) b (cuts i) words order backstep
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (positive j))
              let W := ((D i).plan (Q i)).working
              request.Refines W ∧ (key i).SameBeforeCeiling W ∧ W.jetOrder ≤ bound i ∧ W.taylorOrder ≤ bound i ∧
                (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧ backstep ≤ W.backstep ∧
                (D i).familyReserve (Q i) ≤ padding ∧
                RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  classical
  obtain ⟨needed, lead, step, step0, leadLe, prepare⟩ := select_sheetCleanupBatchWith K D supply
    (region := fun key : PacketRequest m n k b × ℝ => key.1.ordinary.larger)
    (fits := fun i key Q W => key.1.SameBeforeCeiling W ∧ (D i).familyReserve Q ≤ max key.2 0)
    native cuts words
  refine ⟨needed, lead, step, step0, leadLe, fun order enough => ?_⟩
  obtain ⟨key, bound, cap, radius, room, radius0, cap0, serve⟩ := prepare order enough
  let reserve (i : κ) := max (key i).2 0
  let padding := ∑ i, reserve i
  have reserve0 (i : κ) : 0 ≤ reserve i := le_max_right _ _
  refine ⟨fun i => (key i).1, bound, cap, radius, padding, room, radius0, cap0,
    Finset.sum_nonneg (fun i _ => reserve0 i), ?_⟩
  intro backstep angles positive below
  obtain ⟨Q, paid⟩ := serve backstep positive below
  refine ⟨Q, fun i => ?_⟩
  obtain ⟨refines, ⟨same, ownReserve⟩, jet, taylor, held, clock, reply⟩ := paid i
  have le : reserve i ≤ padding :=
    Finset.single_le_sum (f := reserve) (fun j _ => reserve0 j) (Finset.mem_univ i)
  exact ⟨refines, same, jet, taylor, held, clock, ownReserve.trans le, reply⟩

#print axioms select_sheetCleanupBatch
#print axioms select_sheetCleanupBatch_withReserve

end Hilbert16.CleanRoom

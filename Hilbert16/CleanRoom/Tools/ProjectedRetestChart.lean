import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.FlagOperations
/-! # Projecting a passive extension to the original real room

Restrict the wide chart by the old real product room. Each retained
scale is then read by the same triangular row as in the original chart.
Source: `02-flags.tex:94–130`, `04-calculus.tex:1107–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.FlagSequences
open Refinement

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}

private theorem project_append (t : Space S.ordinaryCount) (s : Space S.freeCount) :
    project S free (Fin.append t s) = Fin.append (ordinary S t) (s ∘ free) :=
  coordinatePullback_append S.retainedOrdinary free t s

/-- A unit slice along the chart's reference tail is a unit slice along
the prescribed saturation sequence. -/
theorem slice_of_retest_chart
    (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N))
    {V : Set (Space S.freeCount)}
    (room : PrimitiveRooms.slice D free (fun _ => 1) V) : slice S free V := by
  obtain ⟨M,far⟩ := eventually_atTop.mp room
  apply eventually_atTop.mpr
  refine ⟨M + N, fun q hq s near same => ?_⟩
  have eq : q - N + N = q := by omega
  have reference : (fun j => D.reference (q - N) (Fin.natAdd S.ordinaryCount j)) =
      fun j => S.flag.sequence.scale q (S.signature.freeNode j) := by
    simp only [refs, eq, point, Fin.append_right]
  apply far (q - N) (by omega) s
  · simpa only [reference] using near
  · intro i
    exact (same i).trans (congrFun reference (free i)).symm

/-- Keeping the old ordinary and free slots inside their actual product
room preserves the references and the unit slice in the added slots. -/
theorem retest_projected_chart
    (eligible : FloorPlan.eligible S free)
    (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (positive : D.freeDomain = {s | ∀ j, 0 < s j})
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N)) :
    ∃ D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit,
      D'.reference = D.reference ∧ D'.scale = D.scale ∧ D'.background = D.background ∧
      D'.ordinaryDomain ⊆ D.ordinaryDomain ∧
      MapsTo (project S free) D'.domain P.core.realDomain ∧
      PrimitiveRooms.slice D' free (fun _ => 1) D'.freeDomain ∧
      slice S free D'.freeDomain := by
  let ord := D.ordinaryDomain ∩ (ordinary S) ⁻¹' P.core.ordinaryDomain
  let selectFree : Space S.freeCount →L[ℝ] Space k := coordinateSelector free
  let room := D.freeDomain ∩ selectFree ⁻¹' P.core.freeDomain
  have limit := (retest_chart_projection S free eligible).1
  have covered (q : ℕ) : project S free (D.reference q) ∈ P.core.realDomain := by
    rw [refs, (retest_chart_projection S free eligible).2]
    exact A.admissible _
  have coveredParts (q : ℕ) := (P.core.real_domain_product _).mp (covered q)
  let D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit :=
    { D with
      ordinaryDomain := ord
      ordinary_open := D.ordinary_open.inter (P.core.ordinaryDomain_open.preimage (ordinary S).continuous)
      ordinary_contains := ⟨D.ordinary_contains, by
        change ordinary S S.flag.ordinaryLimit ∈ P.core.ordinaryDomain
        rw [limit]
        exact P.core.ordinary_contains⟩
      freeDomain := room
      free_open := D.free_open.inter (P.core.freeDomain_open.preimage selectFree.continuous)
      scale_analytic := D.scale_analytic.mono fun _ h => ⟨h.1.1,h.2.1⟩
      background_analytic := D.background_analytic.mono inter_subset_left
      background_bounded := fun t ht => D.background_bounded t ht.1
      positive := fun t ht s hs => D.positive t ht.1 s hs.1
      free_identity := fun t ht s hs => D.free_identity t ht.1 s hs.1
      dependency := fun t ht s hs => D.dependency t ht.1 s hs.1
      reference_ordinary := fun q => ⟨D.reference_ordinary q, by
        change (fun i => D.reference q (Fin.castAdd S.freeCount (S.retainedOrdinary i))) ∈
          P.core.ordinaryDomain
        simpa only [project, packetOrdinaryInput, Fin.append_left] using (coveredParts q).1⟩
      reference_free := fun q => ⟨D.reference_free q, by
        change (fun j => D.reference q (Fin.natAdd S.ordinaryCount (free j))) ∈ P.core.freeDomain
        simpa only [project, packetFreeInput, Fin.append_right] using (coveredParts q).2⟩ }
  have shape : D'.freeDomain = {s | (∀ j, 0 < s j) ∧ s ∘ free ∈ P.core.freeDomain} := by
    change room = _
    rw [show room = D.freeDomain ∩ selectFree ⁻¹' P.core.freeDomain from rfl, positive]
    rfl
  have sliced : PrimitiveRooms.slice D' free (fun _ => 1) D'.freeDomain :=
    PrimitiveRooms.unit_slice P.core.freeDomain shape
  refine ⟨D',rfl,rfl,rfl,inter_subset_left,?_,sliced,slice_of_retest_chart D' N refs sliced⟩
  intro x hx
  apply (P.core.real_domain_product _).mpr
  simpa only [project,packetOrdinaryInput,packetFreeInput,Fin.append_left,Fin.append_right] using
    (show (fun i => x (Fin.castAdd S.freeCount (S.retainedOrdinary i))) ∈ P.core.ordinaryDomain ∧
      (fun j => x (Fin.natAdd S.ordinaryCount (free j))) ∈ P.core.freeDomain from ⟨hx.1.2,hx.2.2⟩)

/-- On the projected room, every old scale equals the corresponding
scale of the original chart, by the triangular dependency equations. -/
theorem retest_projected_scales
    (eligible : FloorPlan.eligible S free)
    (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (maps : MapsTo (project S free) D.domain C.domain)
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i) :
    ∀ x ∈ D.domain, ∀ i, D.scale x (S.oldNode i) = C.scale (project S free x) i := by
  classical
  intro x hx first
  let t := packetOrdinaryInput (n := S.ordinaryCount) (k := S.freeCount) x
  let s := packetFreeInput (n := S.ordinaryCount) (k := S.freeCount) x
  have split : Fin.append t s = x := Fin.append_castAdd_natAdd
  have admissible := maps hx
  rw [← split, project_append] at admissible ⊢
  have ht : t ∈ D.ordinaryDomain := hx.1
  have hs : s ∈ D.freeDomain := hx.2
  have ht' : ordinary S t ∈ C.ordinaryDomain := by simpa only [RealFlagCoordinates.domain, Fin.append_left] using admissible.1
  have hs' : s ∘ free ∈ C.freeDomain := by simpa only [RealFlagCoordinates.domain, Fin.append_right] using admissible.2
  apply (measure fun i : Fin m => m - i.val).wf.induction first
  intro i ih
  by_cases h : i ∈ range F.freeNode
  · obtain ⟨j,rfl⟩ := h
    rw [eligible.1 j,D.free_identity t ht s hs,C.free_identity _ ht' _ hs']
    rfl
  · have row : S.signature.coefficient (S.oldNode i) =
        extendScaleCoefficient S.oldNode (F.coefficient i) := by
      funext j
      by_cases hj : j ∈ range S.oldNode
      · obtain ⟨a,rfl⟩ := hj
        rw [extendScaleCoefficient_old,S.old_coefficient i h]
      · rw [extendScaleCoefficient_new _ _ _ hj,S.no_new_old_terms i h j hj]
    have sums : (∑ j, F.coefficient i j * D.scale (Fin.append t s) (S.oldNode j)) =
        ∑ j, F.coefficient i j * C.scale (Fin.append (ordinary S t) (s ∘ free)) j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases after : i < j
      · have later : m - j.val < m - i.val := by
          have : i.val < j.val := after
          omega
        rw [ih j later]
      · rw [F.triangular i j (le_of_not_gt after),zero_mul,zero_mul]
    apply Real.log_injOn_pos (D.positive t ht s hs _) (C.positive _ ht' _ hs' _)
    rw [D.dependency t ht s hs _ (S.old_dependent i h),C.dependency _ ht' _ hs' i h,
      row,extendScaleCoefficient_sum,sums,backgrounds]

#print axioms retest_projected_chart
#print axioms slice_of_retest_chart
#print axioms retest_projected_scales

end Hilbert16.CleanRoom

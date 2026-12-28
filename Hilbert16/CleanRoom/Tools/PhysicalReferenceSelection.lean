import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.PhysicalDerivativeUniqueness
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.UnboundedCenterLine
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The physical points in the actual regular ambient chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y W Z : Endpoint source}

private theorem line_mem_segment {D : ℕ} (j : Fin D) (x : Space D)
    {t h : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    coordinateLine j x 1 t ∈ segment ℝ x (coordinateLine j x 1 h) := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨α,β,ha,hb,sum,eq⟩ := ht
  simp only [smul_zero,zero_add,smul_eq_mul] at eq
  refine ⟨α,β,ha,hb,sum,?_⟩
  funext l
  simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [← eq]
  linear_combination x l * sum

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restore the actual physical derivative value in the last
ordinary coordinate of the given regular chart. On a selected
tail its inverse reads the very original physical anchor.
The retained lower and free coordinates are unchanged. -/
theorem physical_regular_reference {p l a parent : ℕ} {z : Fin Y.n}
    (b : Space a) (u : Space 1)
    (direction : Y.NormalizedDirection parent z p) (hp : 0 < p)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n) (dimW : W.n = a+1)
    (start : Y.Earlier W) (later : W.Earlier Z)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
    (oldPhysical : ∀ i, w i = derivativeValues Y z p (Y.indexAt Z (start.trans later) i))
    (centerZero : ∀ i, W.inputAt Z later (Z.anchors.point i)
      (Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a))) = 0)
    (retained : ∀ i (j : Fin (Y.n+Y.k)), j ≠ Fin.castAdd Y.k z →
      Y.inputAt Z (start.trans later) (Z.anchors.point i) j =
        Y.anchors.point (Y.indexAt Z (start.trans later) i) j) :
    ∃ x : ℕ → Space (W.n+W.k),
      Tracks W.anchors.point W.b x (W.indexAt Z later) ∧
      (∀ i, x i (Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a))) = w i) ∧
      (∀ i j, j ≠ Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a)) →
        x i j = W.inputAt Z later (Z.anchors.point i) j) ∧
      ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain ∧
        Y.inputAt W start (x i) = Y.anchors.point (Y.indexAt Z (start.trans later) i) := by
  let center := W.inputAt Z later ∘ Z.anchors.point
  let zW := Fin.cast dimW.symm (Fin.last a)
  let qW := Fin.castAdd W.k zW
  let qY := Fin.castAdd Y.k z
  let x (i : ℕ) := Function.update (center i) qW (w i)
  have read (i : ℕ) : x i qW = w i := Function.update_self _ _ _
  have unchanged (i : ℕ) (j : Fin (W.n+W.k)) (ne : j ≠ qW) : x i j = center i j :=
    Function.update_of_ne ne _ _
  have wf (j : Fin W.k) : Fin.natAdd W.n j ≠ qW := by
    intro eq
    have read := congrArg Fin.val eq
    have lt := zW.isLt
    simp only [qW,Fin.val_castAdd,Fin.val_natAdd] at read
    omega
  have tr := later.tracks_anchors
  have baseZero : W.b zW = 0 := by
    have lim := tendsto_pi_nhds.mp tr.2.1 zW
    have zero : Tendsto (fun i => center i qW) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun i => (centerZero i).symm
    exact tendsto_nhds_unique lim zero
  have tracking : Tracks W.anchors.point W.b x (W.indexAt Z later) := by
    refine ⟨tr.1,?_,?_⟩
    · apply tendsto_pi_nhds.mpr
      intro j
      by_cases eq : j = zW
      · subst j
        rw [baseZero]
        exact small.congr fun i => (read i).symm
      · have ne : Fin.castAdd W.k j ≠ qW := fun h => eq (Fin.castAdd_inj.mp h)
        exact (tendsto_pi_nhds.mp tr.2.1 j).congr fun i => (unchanged i _ ne).symm
    · intro ε hε
      filter_upwards [tr.2.2 ε hε] with i hi j
      rw [unchanged i _ (wf j)]
      exact hi j
  have inside : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain := by
    filter_upwards [tracking.2.1.eventually
      (W.field.core.ordinaryDomain_open.mem_nhds W.field.core.ordinary_contains)] with i hi
    have prev := (W.field.core.real_domain_product _).mp (later.inside _ (Z.anchors.admissible i))
    refine (W.field.core.real_domain_product _).mpr ⟨hi,?_⟩
    have free : W.field.freeInput (x i) = W.field.freeInput (center i) := by
      funext j
      exact unchanged i _ (wf j)
    change W.field.freeInput (x i) ∈ W.field.core.freeDomain
    rw [free]
    exact prev.2
  let mapped := Y.inputAt W start ∘ x
  let prior := start.trans later
  let old := Y.anchors.point ∘ Y.indexAt Z prior
  have mappedTrack : Tracks Y.anchors.point Y.b mapped (Y.indexAt Z prior) := by
    rw [Endpoint.indexAt_trans start later]
    exact start.tracks tracking inside
  have sameOff (i : ℕ) (j : Fin (Y.n+Y.k)) (ne : j ≠ qY) : mapped i j = old i j := by
    let place := InputPlace.ofIndex j
    have ret : place.retained a := by
      unfold place
      induction j using Fin.addCases with
      | left j =>
        rw [InputPlace.ofIndex_left]
        change j.val < a
        have different : j ≠ z := fun e => ne (congrArg (Fin.castAdd Y.k) e)
        have jl := j.isLt
        by_contra! h
        exact different (Fin.ext (by omega))
      | right j => simp [InputPlace.ofIndex_right,InputPlace.retained]
    let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
      (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
    let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
      (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
    have suffix : W.instructions.drop Y.instructions.length =
        [.absorb f] ++ Replacement.regular b u 0 g := by
      rw [steps,List.append_assoc,List.drop_append_of_le_length le_rfl]
      simp only [List.drop_length,List.nil_append,f,g]
    have maps := W.retained_suffixes Y start
    rw [suffix] at maps
    obtain ⟨h,_,maps⟩ := maps
    have follow : Follows Instruction.keeps ([.absorb f] ++ Replacement.regular b u 0 g) place place := by
      rw [follows_append]
      exact ⟨place,(follows_single _ _ _ _).mpr rfl,Replacement.withFresh_keeps b u 0 g _ ret⟩
    have keep := maps place place follow (InputPlace.valid_index j)
    have readX := keep.2 (x i)
    have readC := keep.2 (center i)
    have adjust : place.read (x i) = place.read (center i) := by
      cases eq : place with
      | ordinary l =>
        have lt : l < W.n := by simpa only [eq,InputPlace.valid] using keep.1
        simp only [eq,InputPlace.read,dite_eq_left lt]
        apply unchanged
        intro bad
        have ord := congrArg Fin.val bad
        change l = a at ord
        have low : l < a := by simpa only [eq,InputPlace.retained] using ret
        omega
      | free l =>
        have lt : l < W.k := by simpa only [eq,InputPlace.valid] using keep.1
        simp only [eq,InputPlace.read,dite_eq_left lt]
        exact unchanged i _ (wf ⟨l,lt⟩)
    have lower : (Y.inputAt W start (center i)) j = old i j := by
      have eq := congrFun (Endpoint.inputAt_trans start later) (Z.anchors.point i)
      exact (congrFun eq j).symm.trans (retained i j ne)
    calc
      mapped i j = place.read (Y.inputAt W start (x i)) := (InputPlace.read_index _ j).symm
      _ = place.read (x i) := readX
      _ = place.read (center i) := adjust
      _ = place.read (Y.inputAt W start (center i)) := readC.symm
      _ = (Y.inputAt W start (center i)) j := InputPlace.read_index _ j
      _ = old i j := lower
  let height (i : ℕ) := old i qY - mapped i qY
  have endLine (i : ℕ) : coordinateLine qY (mapped i) 1 (height i) = old i := by
    funext j
    by_cases eq : j = qY
    · subst j
      simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,one_mul,mul_one,height]
      ring
    · simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne eq,smul_eq_mul,
        one_mul,mul_zero,add_zero]
      exact sameOff i j eq
  have near : Tendsto (fun i => old i - mapped i) atTop (𝓝 0) := by
    have h := mappedTrack.tendsto_sub Y.anchors.ordinary_converges
    simpa only [old,Function.comp_apply,neg_sub,neg_zero] using h.neg
  have hsmall : Tendsto height atTop (𝓝 0) := (continuous_apply qY).continuousAt.tendsto.comp near
  have mapInside := inside.mono fun i hi => start.inside _ hi
  have free : ∀ᶠ i in atTop, old i ∈ frozenSlice id mapped i := by
    refine Eventually.of_forall fun i j => ?_
    have ne : Fin.natAdd Y.n j ≠ qY := by
      intro eq
      have read := congrArg Fin.val eq
      have lt := z.isLt
      simp only [qY,Fin.val_natAdd,Fin.val_castAdd] at read
      omega
    exact (sameOff i _ ne).symm
  have room := mappedTrack.segment_near mapInside free near zero_lt_one
  have lineRoom : ∀ᶠ i in atTop, ∀ t ∈ uIcc 0 (height i),
      coordinateLine qY (mapped i) 1 t ∈ Y.field.core.realDomain := by
    filter_upwards [room] with i hi t ht
    have mem := line_mem_segment qY (mapped i) ht
    rw [endLine] at mem
    exact (hi _ mem).1
  have sameDerivative : ∀ᶠ i in atTop,
      ambientJet (List.replicate (p-1) qY) (Y.slots (Fin.last Y.d)).value
        (coordinateLine qY (mapped i) 1 (height i)) =
      ambientJet (List.replicate (p-1) qY) (Y.slots (Fin.last Y.d)).value (mapped i) := by
    filter_upwards [inside] with i hi
    rw [endLine]
    have eq := center_coordinate b u dimY last start (Or.inl rfl : W.Earlier W) steps (x i) hi
    rw [Endpoint.inputAt_refl (Or.inl rfl : W.Earlier W),id_eq] at eq
    have readW : (InputPlace.ordinary a).read (x i) = w i := by
      have lt : a < W.n := by omega
      simp only [InputPlace.read,dite_eq_left lt]
      exact read i
    rw [readW] at eq
    have orig := oldPhysical i
    rw [derivativeValues] at orig
    simp only [StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,
      PacketFormula.eval,Function.comp_apply] at orig
    change ambientJet (List.replicate (p-1) qY) (Y.slots (Fin.last Y.d)).value (old i) = _
    have rOld : ambientJet (List.replicate (p-1) qY) (Y.slots (Fin.last Y.d)).value (old i) = w i := orig.symm
    have rMapped : ambientJet (List.replicate (p-1) qY) (Y.slots (Fin.last Y.d)).value (mapped i) = w i := eq
    exact rOld.trans rMapped.symm
  have unique := direction.line_unique hp mappedTrack height hsmall lineRoom sameDerivative
  refine ⟨x,tracking,read,unchanged,?_⟩
  filter_upwards [inside,unique] with i hi hu
  refine ⟨hi,?_⟩
  have e := endLine i
  rw [hu,coordinateLine,zero_smul,add_zero] at e
  exact e

#print axioms physical_regular_reference

end Hilbert16.CleanRoom.InductionCases

import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PackedTrialComparison
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialEquation
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # Trial equations with the original free inputs fixed -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E U W : Endpoint source} {l l' q extra d d' : ℕ} (C : Segment X I E)

open Classical in
/-- The linear part of fixing the original free variables keeps precisely the
other independent coordinates. Source lines `05-elimination.tex:96–98,495–506`. -/
def freezeLinear (W : Endpoint source) : Space (W.n + W.k) →L[ℝ] Space (W.n + W.k) :=
  ContinuousLinearMap.pi fun i =>
    if ∃ j, i.val = W.n + (C.retention.free j).val then 0 else ContinuousLinearMap.proj i

theorem freeze_affine (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freeze W a x = C.freeze W a 0 + C.freezeLinear W x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free j).val
  · simp [freeze, freezeLinear, fixed]
  · simp [freeze, freezeLinear, fixed]

theorem freeze_analyticAt (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    AnalyticAt ℝ (C.freeze W a) x := by
  rw [funext (C.freeze_affine W a)]
  exact analyticAt_const.add ((C.freezeLinear W).analyticAt x)

theorem freeze_dist_le (W : Endpoint source) (a : ℕ) (x y : Space (W.n + W.k)) :
    dist (C.freeze W a x) (C.freeze W a y) ≤ dist x y := by
  classical
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free j).val
  · simp [freeze, fixed]
  · simpa only [Pi.sub_apply, freeze, ite_eq_right fixed] using (norm_le_pi_norm (x - y) i)

theorem freeze_anchor (W : Endpoint source) (a : ℕ) :
    C.freeze W a (W.anchors.point a) = W.anchors.point a := by
  classical
  funext i
  simp [freeze]

theorem freeze_idempotent (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freeze W a (C.freeze W a x) = C.freeze W a x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free j).val <;> simp [freeze, fixed]

/-- Every point of the ambient power ball projects to the prescribed relative
box, with the same radius. Source lines `05-elimination.tex:425–435,495–506`. -/
theorem freeze_mapsTo_box (W : Endpoint source) (a : ℕ) (radius : ℝ) :
    MapsTo (C.freeze W a) (ball (W.anchors.point a) radius) (C.box W a radius) := by
  intro x hx
  have h := C.freeze_dist_le W a x (W.anchors.point a)
  rw [C.freeze_anchor] at h
  exact ⟨h.trans_lt hx, C.freeze_idempotent W a x⟩

/-- Fixing the original free inputs leaves every unknown of a regular system
independent. Source lines `05-elimination.tex:96–98,319–332,495–506,528–564`. -/
theorem freeze_trialPoint (h : W.n = l' + q) (a : ℕ) (x : Space (W.n + W.k)) (v : Space q) :
    C.freeze W a (W.trialPoint h x v) = W.trialPoint h (C.freeze W a x) v := by
  classical
  funext i
  by_cases unknown : l' ≤ i.val ∧ i.val < l' + q
  · have notFree : ¬ ∃ j, i.val = W.n + (C.retention.free j).val := by
      rintro ⟨j, hj⟩
      omega
    simp only [freeze, Endpoint.trialPoint, dite_eq_left unknown, ite_eq_right notFree]
  · simp only [freeze, Endpoint.trialPoint, dite_eq_right unknown]

def packedFreeze (h : W.n = l' + q) (a : ℕ) : Space ((l' + W.k) + q) → Space ((l' + W.k) + q) :=
  (W.trialPackedInputs h).symm ∘ C.freeze W a ∘ W.trialPackedInputs h

theorem packedFreeze_mem_box (h : W.n = l' + q) (a : ℕ) {radius : ℝ} {z : Space ((l' + W.k) + q)}
    (hz : z ∈ ball ((W.trialPackedInputs h).symm (W.anchors.point a)) radius) :
    W.trialPackedInputs h (C.packedFreeze h a z) ∈ C.box W a radius := by
  let pack := W.trialPackedInputs h
  have close : dist (pack z) (W.anchors.point a) < radius := by
    rw [← pack.apply_symm_apply (W.anchors.point a), pack.isometry.dist_eq]
    exact hz
  have projected : pack (C.packedFreeze h a z) = C.freeze W a (pack z) := pack.apply_symm_apply _
  rw [show W.trialPackedInputs h (C.packedFreeze h a z) = C.freeze W a (pack z) from projected]
  exact C.freeze_mapsTo_box W a radius close

/-- In the packed equation the same fixed free values are used for each
trial unknown. Source lines `05-elimination.tex:425–435,528–564`. -/
theorem packedFreeze_append (h : W.n = l' + q) (a : ℕ) (x : Space (l' + W.k)) (v : Space q) :
    C.packedFreeze h a (Fin.append x v) = Fin.append
      (W.retainedTrialValues h (C.freeze W a (W.trialPackedInputs h (Fin.append x 0)))) v := by
  let w := W.trialPackedInputs h (Fin.append x 0)
  have retained : W.retainedTrialValues h w = x := by
    funext j
    change (W.trialPackedInputs h).symm (W.trialPackedInputs h (Fin.append x 0))
      (Fin.castAdd q j) = x j
    rw [LinearIsometryEquiv.symm_apply_apply, Fin.append_left]
  have trial : W.trialPackedInputs h (Fin.append x v) = W.trialPoint h w v := by
    rw [← W.trialPackedInputs_rebuild, retained]
  change (W.trialPackedInputs h).symm (C.freeze W a (W.trialPackedInputs h (Fin.append x v))) = _
  rw [trial, C.freeze_trialPoint, ← W.trialPackedInputs_rebuild, LinearIsometryEquiv.symm_apply_apply]

/-- The tube comparison measures precisely the differentiated difference
with the original free inputs fixed. Source lines `05-elimination.tex:425–435,547–567`. -/
theorem packed_frozen_difference_jets (p : CommonInputs U W extra)
    (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d) (indices' : Fin q → Fin (d' + 1)) (hd' : d' = W.d)
    (a : ℕ) (z : Space ((l' + W.k) + q)) (order : ℕ) :
    ‖iteratedFDeriv ℝ order
      ((fun y => W.packedEquation newSize indices' hd' y - p.pulledPackedEquation oldSize newSize indices hd y) ∘
        C.packedFreeze newSize a) z‖ =
      ‖iteratedFDeriv ℝ order ((fun x => W.equations indices' hd' x - U.equations indices hd (p.project x)) ∘
        C.freeze W a) (W.trialPackedInputs newSize z)‖ := by
  let difference (x : Space (W.n + W.k)) := W.equations indices' hd' x - U.equations indices hd (p.project x)
  have packed : (fun y => W.packedEquation newSize indices' hd' y -
      p.pulledPackedEquation oldSize newSize indices hd y) ∘ C.packedFreeze newSize a =
      (difference ∘ C.freeze W a) ∘ W.trialPackedInputs newSize := by
    funext y
    let pack := W.trialPackedInputs newSize
    let x := pack.symm (C.freeze W a (pack y))
    change W.equations indices' hd' (pack x) -
      U.equations indices hd (U.trialPackedInputs oldSize (p.packedProject oldSize newSize x)) = _
    simp only [p.packedProject_apply, x, pack, LinearIsometryEquiv.apply_symm_apply, difference,
      Function.comp_apply]
  rw [packed]
  exact (W.trialPackedInputs newSize).norm_iteratedFDeriv_comp_right (difference ∘ C.freeze W a) z order

#print axioms freeze_trialPoint
#print axioms freeze_mapsTo_box
#print axioms freeze_analyticAt
#print axioms packedFreeze_mem_box
#print axioms packedFreeze_append
#print axioms packed_frozen_difference_jets

end Hilbert16.CleanRoom.Segment

namespace Hilbert16.CleanRoom.StageHistory

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The parameter projection of the selected solve discards exactly its
unknown block. Source lines `05-elimination.tex:319–332`. -/
theorem retainedTrialValues_eraseGraphState (x : Space ((l + q) + K)) :
    H.endpoint.retainedTrialValues (l := l) rfl x = eraseGraphState x := by
  let E := H.endpoint
  have size : E.n = l + q := rfl
  let pack := E.trialPackedInputs size
  let ordinary (j : Fin l) := x (Fin.castAdd K (Fin.castAdd q j))
  let free (j : Fin K) := x (Fin.natAdd (l + q) j)
  have recover (i : Fin (E.n + E.k)) : pack.symm x (E.trialOrder size i) = x i :=
    congrFun (pack.apply_symm_apply x) i
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · let i := Fin.castAdd E.k (Fin.cast size.symm (Fin.castAdd q j))
    have order : E.trialOrder size i = Fin.castAdd q (Fin.castAdd E.k j) := E.trialOrder_prefix size j
    calc
      _ = pack.symm x (E.trialOrder size i) := congrArg (pack.symm x) order.symm
      _ = x i := recover i
      _ = ordinary j := rfl
      _ = eraseGraphState x (Fin.castAdd K j) := (Fin.append_left ordinary free j).symm
  · let i := Fin.natAdd E.n j
    have order : E.trialOrder size i = Fin.castAdd q (Fin.natAdd l j) := E.trialOrder_free size j
    calc
      _ = pack.symm x (E.trialOrder size i) := congrArg (pack.symm x) order.symm
      _ = x i := recover i
      _ = free j := rfl
      _ = eraseGraphState x (Fin.natAdd l j) := (Fin.append_right ordinary free j).symm

/-- The packed reference inputs enter the actual selected source chart on a
cofinal tail. Source lines `04-calculus.tex:675–687`, `05-elimination.tex:319–332,495–506`. -/
theorem selected_graph_retained_tail (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) :
    let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
    ∀ᶠ a in atTop,
      H.endpoint.retainedTrialValues (l := l) rfl (B.point a) ∈ J.1.problem.sourceDomain := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  obtain ⟨R, _, targets⟩ := J.1.cofinal (PacketRequest.nonempty M (l + q) K (Fin.append c u)).some
  filter_upwards [packetRegime_eventually_of_targets B R (fun x => eraseGraphState x ∈ J.1.problem.sourceDomain)
    targets] with a ha
  rw [H.retainedTrialValues_eraseGraphState]
  exact ha

#print axioms retainedTrialValues_eraseGraphState
#print axioms selected_graph_retained_tail

end Hilbert16.CleanRoom.StageHistory

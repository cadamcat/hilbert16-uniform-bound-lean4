import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The bounded analytic factor of a numerical floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem PacketFormula.bounded_ordinary {v : Space n → ℝ} (cont : ContinuousAt v b)
    (x : ℕ → Space (n + k)) :
    BoundedNear x b (fun y => v (packetOrdinaryInput y)) := by
  let L := |v b| + 1
  have large := cont.abs.eventually (gt_mem_nhds (show |v b| < L by unfold L; linarith))
  obtain ⟨r, hr, cover⟩ := Metric.mem_nhds_iff.mp large
  refine ⟨r, L, hr, add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos,
    Eventually.of_forall ?_⟩
  intro a t ht
  have ht' : |v t| < L := cover ht
  have eq : packetOrdinaryInput (Fin.append t (fun j => x a (Fin.natAdd n j))) = t := by
    funext j
    exact Fin.append_left _ _ _
  exact (congrArg (fun y => |v y|) eq).trans_le ht'.le

variable (J : Endpoint source)

theorem Endpoint.log_unit_admissible (c : ℝ) (v : Space J.n) :
    Stage.wellFormed J.slots J.anchors (.logUnit c v) := by
  unfold Stage.wellFormed PacketFormula.logUnit
  rw [PacketFormula.Admissible]
  refine ⟨isOpen_univ, ?_, ?_, fun _ => trivial, ?_, ?_⟩
  · intro x _
    have hl : AnalyticAt ℂ (fun z : ComplexSpace (PacketFormula.logSupport v).card =>
        ∑ j, (v (PacketFormula.logInputs v j) : ℂ) * z j) x := by
      exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
        ((ContinuousLinearMap.proj j : ComplexSpace (PacketFormula.logSupport v).card →L[ℂ] ℂ).analyticAt _)
    exact analyticAt_cexp.comp (analyticAt_const.add hl).neg
  · intro z _ h
    have eq (j : Fin (PacketFormula.logSupport v).card) : z j = ((z j).re : ℂ) :=
      Complex.ext rfl (by simpa using h j)
    have hr : (fun i => (v (PacketFormula.logInputs v i) : ℂ) * z i) =
        (fun i => ((v (PacketFormula.logInputs v i) * (z i).re : ℝ) : ℂ)) := by
      funext i
      rw [Complex.ofReal_mul, ← eq i]
    rw [hr, ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_im]
  · intro j
    exact PacketFormula.bounded_ordinary (continuous_apply _).continuousAt J.anchors.point
  · refine ⟨(fun j => (J.b (PacketFormula.logInputs v j) : ℂ)), mem_univ _, tendsto_pi_nhds.mpr ?_⟩
    intro i
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp J.anchors.ordinary_converges _)

/-- The optional bounded remainder is a regular analytic unit on
the actual centered ordinary inputs. Source: `05-elimination.tex:593–605`. -/
theorem Width.regular_of_log (w : StageWidth J) (hw : w.logRemainder J) : w.Regular J := by
  rcases hw with unit | ⟨c, v, unit⟩
  · unfold Regular
    rw [unit]
    exact ⟨trivial, PacketFormula.bounded_ordinary (v := fun _ => 1) continuousAt_const _,
      1, one_pos, tendsto_const_nhds⟩
  · let f : Space J.n → ℝ := fun t => Real.exp (-(c + ∑ j, v j * t j))
    have cont : Continuous f := by unfold f; fun_prop
    have eq : J.history.value w.unit = fun x => f (packetOrdinaryInput x) := by
      rw [unit]
      funext x
      exact FloorPlan.logUnit_value c v _ _ x
    refine ⟨unit.symm ▸ J.log_unit_admissible c v, ?_, f J.b, Real.exp_pos _, ?_⟩
    · rw [eq]
      exact PacketFormula.bounded_ordinary cont.continuousAt _
    · rw [eq]
      exact (cont.tendsto _).comp J.anchors.ordinary_converges

#print axioms Width.regular_of_log

end Hilbert16.CleanRoom

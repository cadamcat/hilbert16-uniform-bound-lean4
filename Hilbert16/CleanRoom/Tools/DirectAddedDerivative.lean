import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The inserted affine row at the matched reference

The flag row determines its analytic germ at the ordinary base.
The comparison on every regime extends to a neighborhood of each
late reference input in all independent coordinates. The actual row
then has the prescribed affine derivative there.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W : Endpoint source} {R : FloorPlan W}
  {K : PacketCore U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}

/-- The actual directional derivative of a prescribed affine added
row is read at the selected regime's independent inputs. -/
theorem addedRows.affine_partial_at_anchors (rows : R.addedRows K)
    (B : PacketRegimeWitness K) {i : Fin R.extension.scaleCount}
    (fresh : i ∉ range R.extension.oldNode) (dep : i ∉ range R.extension.signature.freeNode)
    (c : ℝ) (g : Space R.extension.ordinaryCount →L[ℝ] ℝ)
    (model : ∀ (u : Space R.extension.ordinaryCount) (z : Space R.extension.scaleCount),
      R.extension.flag.backgroundValue i (Fin.append u z) = c + g u) :
    ∀ᶠ a in atTop, ∀ v, Target.backgroundPartial K (B.point a) v i = g (packetOrdinaryInput v) := by
  obtain ⟨f,an,D,op,base,flag,real⟩ := rows i fresh dep
  have germ : f =ᶠ[𝓝 R.extension.flag.ordinaryLimit] (fun u => c+g u) := by
    apply germ_of_flag R.extension.flag an (analyticAt_const.add (g.analyticAt _))
    filter_upwards [op.mem_nhds base] with u hu z hz
    have ordinary : packetOrdinaryInput (n := R.extension.ordinaryCount) (k := R.extension.scaleCount)
        (Fin.append u z) = u := funext fun j => Fin.append_left u z j
    have eq := flag _ hz (ordinary.symm ▸ hu)
    rw [ordinary] at eq
    exact eq.symm.trans (model _ _)
  let L : Space (R.extension.ordinaryCount+R.extension.freeCount) →L[ℝ] Space R.extension.ordinaryCount :=
    coordinateSelector (Fin.castAdd R.extension.freeCount)
  have all (V : PacketRegimeWitness K) : ∀ᶠ a in atTop,
      K.realBackgroundFunction (V.point a) i = c + g (L (V.point a)) := by
    filter_upwards [real V,V.ordinary_converges.eventually germ] with a ha hb
    exact ha.trans hb
  obtain ⟨r,hr,test⟩ := ordinary_free_box B (fun x => K.realBackgroundFunction x i = c + g (L x)) all 1
  filter_upwards [test,B.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a ha near v
  have ord : L (B.point a) ∈ ball R.extension.flag.ordinaryLimit r := near
  have eq : (fun x => K.realBackgroundFunction x i) =ᶠ[𝓝 (B.point a)] (fun x => c+g (L x)) := by
    filter_upwards [K.realDomain_open.mem_nhds (B.admissible a),
      L.continuous.tendsto (B.point a) |>.eventually (isOpen_ball.mem_nhds ord),
      ball_mem_nhds (B.point a) (show (0:ℝ) < 1 by norm_num)] with x hx ho close
    apply ha x hx
    · intro j
      exact (dist_le_pi_dist (L x) R.extension.flag.ordinaryLimit j).trans_lt ho
    · intro j
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist x (B.point a) _).trans_lt close).le
  rw [Target.backgroundPartial,eq.fderiv_eq]
  have deriv : HasFDerivAt (fun x => c + g (L x)) (g.comp L) (B.point a) :=
    (g.comp L).hasFDerivAt.const_add c
  rw [deriv.fderiv]
  rfl

#print axioms addedRows.affine_partial_at_anchors

end Hilbert16.CleanRoom.FloorPlan

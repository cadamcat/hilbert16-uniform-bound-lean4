import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionNumericalRowGerm
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact affine rows on the physical reference

The numerical chain has zero rows until its final bounded
residual, where the model is affine of coefficient one. Analytic
uniqueness makes these the actual rows on every admitted regime
of the selected physical chart. Source: `05-elimination.tex:103–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G H : Endpoint source} {R : FloorPlan G} (rows : R.ReferenceRowModels H)
  (center : H.b = 0) (i : Fin R.extension.scaleCount)
  (fresh : i ∉ range R.extension.oldNode) (dep : i ∉ range R.extension.signature.freeNode)
  (a : Fin H.m) (index : a.val = i.val) (actualDep : a ∉ range H.F.freeNode)

include rows center fresh dep index actualDep

/-- The selected all-regime model of a numerically zero row is
identically zero. -/
theorem ReferenceRowModels.zero_regimes
    (zero : ∀ u z, R.extension.flag.backgroundValue i (Fin.append u z) = 0) :
    ∀ W : PacketRegimeWitness H.field.core,
      ∀ᶠ t in atTop, H.field.core.realBackgroundFunction (W.point t) a = 0 := by
  obtain ⟨f,an,values,actual⟩ := rows i fresh dep
  have germ := R.numerical_row_germ_unique i an
    (analyticAt_const : AnalyticAt ℝ (fun _ : Space (R.extension.ordinaryCount-G.n) => (0 : ℝ)) 0)
    values (Eventually.of_forall fun u z _ => zero u z)
  obtain ⟨size,read⟩ := (actual.congr_germ center germ) a index actualDep
  exact read

/-- The selected all-regime model of a terminal bounded row has
unit derivative in the literal residual coordinate. -/
theorem ReferenceRowModels.affine_regimes
    (j : Fin R.extension.ordinaryCount) (small : j.val < R.extension.ordinaryCount-G.n)
    (ξ : Fin (H.n+H.k)) (position : ξ.val = j.val) (c : ℝ)
    (affine : ∀ u z, R.extension.flag.backgroundValue i (Fin.append u z) = c+u j) :
    ∀ W : PacketRegimeWitness H.field.core,
      ∀ᶠ t in atTop, H.field.core.realBackgroundFunction (W.point t) a = c+W.point t ξ := by
  obtain ⟨f,an,values,actual⟩ := rows i fresh dep
  let j' : Fin (R.extension.ordinaryCount-G.n) := ⟨j.val,small⟩
  let proj : Space (R.extension.ordinaryCount-G.n) →L[ℝ] ℝ := ContinuousLinearMap.proj j'
  have model : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
      R.extension.flag.backgroundValue i (Fin.append u z) = c+proj (additions R.extension u) := by
    apply Eventually.of_forall
    intro u z _
    rw [affine]
    change c+u j = c+additions R.extension u j'
    rw [additions_apply]
    rfl
  have germ := R.numerical_row_germ_unique i an (analyticAt_const.add (proj.analyticAt 0)) values model
  obtain ⟨size,read⟩ := (actual.congr_germ center germ) a index actualDep
  intro W
  filter_upwards [read W] with t ht
  have eq : Fin.castAdd H.k (Fin.castLE size j') = ξ := Fin.ext position.symm
  change H.field.core.realBackgroundFunction (W.point t) a = c+W.point t (Fin.castAdd H.k (Fin.castLE size j')) at ht
  rwa [eq] at ht

#print axioms ReferenceRowModels.zero_regimes
#print axioms ReferenceRowModels.affine_regimes

end Hilbert16.CleanRoom.FloorPlan

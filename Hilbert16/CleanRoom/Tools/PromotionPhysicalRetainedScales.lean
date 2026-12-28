import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.TrackedRegime
/-! # Exact retained scales at paired physical references

The common room of a chronological retest contains the prescribed
physical anchors. Every retained scale is therefore the exact old
scale at its matched physical point. Source:
`04-calculus.tex:1121–1133,05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The retained scale identities hold at the two matched physical
points, before any subsequent record correction. -/
theorem matched_ordinary_physical_scales {t u v : ℕ → ℕ} (same : p.SameStage t)
    (hu : StrictMono u) (hv : StrictMono v) (clock : ∀ᶠ i in atTop, t (v i) = u i)
    (j : Fin E.n) {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 (E.b j))) :
    let x := fun i => Function.update (D.anchors.point (v i)) (Fin.castAdd D.k (p.ordinary j)) (w i)
    let y := fun i => Function.update (E.anchors.point (u i)) (Fin.castAdd E.k j) (w i)
    ∀ᶠ i in atTop, ∀ z, D.field.scale (x i) (p.node z) = E.field.scale (y i) z := by
  intro x y
  obtain ⟨newTrack,oldTrack,newInside,oldInside,project,newFree,oldFree⟩ :=
    p.matched_ordinary_physical_points same hu hv clock j small
  obtain ⟨r,hr,room⟩ := same.2.2.2.1
  have near := Metric.tendsto_nhds.mp newTrack.2.1 r hr
  filter_upwards [hv.tendsto_atTop.eventually room,near,project] with i hi hn hp
  obtain ⟨ε,hε,common⟩ := hi
  have hf : dist (D.field.freeInput (x i)) (D.field.freeInput (D.anchors.point (v i))) < ε := by
    rw [newFree i,dist_self]
    exact hε
  change dist (D.field.ordinaryInput (x i)) D.b < r at hn
  have eq := (common (x i) hn hf).2.2.2.1
  rwa [hp] at eq

#print axioms matched_ordinary_physical_scales

end Hilbert16.CleanRoom.Retention

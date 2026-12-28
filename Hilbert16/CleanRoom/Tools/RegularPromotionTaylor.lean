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
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionRegularAxis
import Hilbert16.CleanRoom.Tools.PromotionTaylorCenters
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Taylor bounds read on the regular derivative chart

The regular replacement keeps all other ordinary and free
coordinates. At its zero section the derivative of next-to-top
order is exactly zero. The measured center and the actual
zero-section center thus have the required Taylor comparison on
the original normalized chart. Source: `05-elimination.tex:836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y W : Endpoint source} {r p l a precision : ℕ} {z : Fin Y.n}

set_option maxHeartbeats 3200000 in
/-- The uniform estimate applies directly to the independent
inputs of the regular chart, before any anchor correction. -/
theorem regular_promotion_taylor (direction : Y.NormalizedDirection p z r) (large : 1 < r)
    (precise : r ≤ precision) (b : Space a) (guess : Space 1)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n) (dimW : W.n = a+1) (start : Y.Earlier W)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let j := Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a))
    ∃ K : ℝ, 0 < K ∧ ∀ {x y u : ℕ → Space (W.n+W.k)} {s t v : ℕ → ℕ},
      Tracks W.anchors.point W.b x s → Tracks W.anchors.point W.b y t → Tracks W.anchors.point W.b u v →
      (∀ᶠ i in atTop, x i ∈ W.field.core.realDomain) →
      (∀ᶠ i in atTop, y i ∈ W.field.core.realDomain) →
      (∀ᶠ i in atTop, u i ∈ W.field.core.realDomain) →
      (∀ᶠ i in atTop, y i ∈ frozenSlice id x i) →
      (∀ᶠ i in atTop, x i j = 0) → (∀ᶠ i in atTop, y i j = 0) →
      ∀ ρ : ℕ → ℝ, (∀ᶠ i in atTop, 0 < ρ i) → Tendsto ρ atTop (𝓝 0) →
      (∀ᶠ i in atTop, ∀ q, q ≠ j → dist (x i q) (y i q) ≤ A * ρ i^precision) →
      (∀ᶠ i in atTop, ∀ q < r,
        |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
          (Y.inputAt W start (y i))| ≤ B * ρ i^(r-q)) →
      (∀ᶠ i in atTop, ∀ q, q ≠ j → x i q = u i q) →
      (∀ᶠ i in atTop, |u i j| ≤ ρ i) →
      ∀ᶠ i in atTop, |(Y.slots (Fin.last Y.d)).value (Y.inputAt W start (u i))| ≤ K * ρ i^r := by
  dsimp only
  obtain ⟨K,hK,taylor⟩ := Y.promoted_taylor_at_actual_center direction large precise A B hA hB
  refine ⟨K,hK,?_⟩
  intro x y u s t v tx ty tu hx hy hu free zeroX zeroY ρ pos lim off lower same value
  let X := Y.inputAt W start ∘ x
  let Y' := Y.inputAt W start ∘ y
  let U := Y.inputAt W start ∘ u
  have tX := start.tracks tx hx
  have tY := start.tracks ty hy
  have tU := start.tracks tu hu
  have hX := hx.mono fun _ h => start.inside _ h
  have hY := hy.mono fun _ h => start.inside _ h
  obtain ⟨hk,_⟩ := Endpoint.inputAt_free start
  have fixed : ∀ᶠ i in atTop, Y' i ∈ frozenSlice id X i := by
    filter_upwards [free] with i hi q
    change Y.inputAt W start (y i) (Fin.natAdd Y.n q) = Y.inputAt W start (x i) (Fin.natAdd Y.n q)
    rw [start.read_free hk,start.read_free hk]
    exact hi (Fin.cast hk q)
  have coordinate := regular_axis_coordinate b guess dimY last dimW start steps
  have gapX : ∀ᶠ i in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (X i) = 0 := by
    filter_upwards [hx,zeroX] with i hi hz
    exact (coordinate _ hi).trans hz
  have gapY : ∀ᶠ i in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (Y' i) = 0 := by
    filter_upwards [hy,zeroY] with i hi hz
    exact (coordinate _ hi).trans hz
  have retained := regular_axis_retained_slots b guess dimY last dimW start steps
  have err : ∀ᶠ i in atTop, ∀ j, j ≠ Fin.castAdd Y.k z → dist (X i j) (Y' i j) ≤ A * ρ i^precision := by
    filter_upwards [off] with i hi j hj
    obtain ⟨q,hq,read⟩ := retained j hj
    change dist (Y.inputAt W start (x i) j) (Y.inputAt W start (y i) j) ≤ _
    rw [read,read]
    exact hi q hq
  have common : ∀ᶠ i in atTop, ∀ j, j ≠ Fin.castAdd Y.k z → X i j = U i j := by
    filter_upwards [same] with i hi j hj
    obtain ⟨q,hq,read⟩ := retained j hj
    change Y.inputAt W start (x i) j = Y.inputAt W start (u i) j
    rw [read,read]
    exact hi q hq
  have close : Tendsto (fun i => U i-X i) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases eq : j = Fin.castAdd Y.k z
    · subst j
      have lim := (tendsto_pi_nhds.mp tU.2.1 z).sub (tendsto_pi_nhds.mp tX.2.1 z)
      change Tendsto (fun i => U i (Fin.castAdd Y.k z)-X i (Fin.castAdd Y.k z)) atTop (𝓝 (0 : ℝ))
      simpa only [sub_self] using lim
    · apply tendsto_const_nhds.congr'
      filter_upwards [common] with i hi
      change (0 : ℝ) = U i j-X i j
      rw [← hi j eq,sub_self]
  have physical : ∀ᶠ i in atTop, |ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (U i)| ≤ ρ i := by
    filter_upwards [value,hu] with i hv hi
    rw [show ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (U i) = u i (Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a))) from coordinate _ hi]
    exact hv
  exact taylor tX tY hX hY fixed gapX gapY ρ pos lim err lower common close physical

#print axioms regular_promotion_taylor

end Hilbert16.CleanRoom.InductionCases

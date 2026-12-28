import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Tools.PrimitiveChartComposition
import Hilbert16.CleanRoom.Tools.PrimitiveSaturationComposition
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inserted background germs on the common primitive chart

The composite test compares an earlier inserted row with its actual
prior ordinary formula. The further inserted rows are unchanged by
the restriction of the numerical flag chart. Source:
`04-calculus.tex:1121–1137`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts
open scoped Topology

variable {Tag T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  (S : FlagSaturation (packetOrdinaryFlag P.core A))
  {Y : RealPacketField T S.signature S.ordinaryCount S.flag.ordinaryLimit} {B : PacketRegimeWitness Y.core}
  (t : ℕ → ℕ) (ht : StrictMono t)
  (scales : ∀ a i, B.flag.scale a i = S.flag.sequence.scale (t a) i)
  (ordinary : ∀ a i, B.point a (Fin.castAdd S.freeCount i) = S.flag.ordinary (t a) i)
  (W : FlagSaturation (packetOrdinaryFlag Y.core B)) (next : Fin S.freeCount ↪o Fin W.freeCount)
  (keep : ∀ i, W.oldNode (S.signature.freeNode i) = W.signature.freeNode (next i))
  {K' : PacketCore U W.signature W.ordinaryCount W.flag.ordinaryLimit}

local notation "V" => (S.retainingPriorChart t scales ordinary W next keep)
local notation "C" => (S.composeAlong t ht scales ordinary V)

include ht ordinary in
/-- The selected earlier coordinates have the same limiting values. -/
theorem prior_ordinary_limit : (coordinateSelector (𝕜 := ℝ) W.retainedOrdinary) W.flag.ordinaryLimit = S.flag.ordinaryLimit := by
  funext i
  change W.flag.ordinaryLimit (W.retainedOrdinary i) = S.flag.ordinaryLimit i
  have h := tendsto_pi_nhds.mp W.flag.ordinary_converges (W.retainedOrdinary i)
  have old := (tendsto_pi_nhds.mp S.flag.ordinary_converges i).comp (ht.comp W.strictMono).tendsto_atTop
  exact tendsto_nhds_unique h (old.congr (fun a => ((W.retained_values a i).trans (ordinary _ i)).symm))

set_option maxHeartbeats 3000000 in
/-- For an earlier inserted dependent row, both actual root tests
read its ordinary germ on the same retained coordinates. -/
theorem prior_added_row_germ (old : Added (P := P) (A := A) S Y.core) (new : Added (P := P) (A := A) C K')
    (i : Fin S.scaleCount) (fresh : i ∉ range S.oldNode) (dep : i ∉ range S.signature.freeNode) :
    ∃ (g : Space S.ordinaryCount → ℝ) (g' : Space W.ordinaryCount → ℝ),
      AnalyticAt ℝ g S.flag.ordinaryLimit ∧ AnalyticAt ℝ g' W.flag.ordinaryLimit ∧
      (∀ x ∈ Y.core.realDomain, Y.core.realBackgroundFunction x i = g (packetOrdinaryInput x)) ∧
      (∀ x ∈ K'.realDomain, K'.realBackgroundFunction x (W.oldNode i) = g' (packetOrdinaryInput x)) ∧
      g' =ᶠ[𝓝 W.flag.ordinaryLimit] (g ∘ coordinateSelector (𝕜 := ℝ) W.retainedOrdinary) := by
  have outside : W.oldNode i ∉ range (C).oldNode := by
    rintro ⟨j,hj⟩
    exact fresh ⟨j,W.oldNode.injective hj⟩
  obtain ⟨g,an,U₀,op,base,formula,real,formal⟩ := old i fresh dep
  obtain ⟨g',an',U₁,op',base',formula',real',formal'⟩ := new (W.oldNode i) outside (W.old_dependent i dep)
  refine ⟨g,g',an,an',real,real',?_⟩
  let π := coordinateSelector (𝕜 := ℝ) W.retainedOrdinary
  have lim : π W.flag.ordinaryLimit = S.flag.ordinaryLimit := prior_ordinary_limit S t ht ordinary W
  have analytic : AnalyticAt ℝ (g ∘ π) W.flag.ordinaryLimit :=
    (show AnalyticAt ℝ g (π W.flag.ordinaryLimit) by rw [lim]; exact an).comp (π.analyticAt _)
  apply FloorPlan.germ_of_flag (V).flag an' analytic
  have near : Tendsto π (𝓝 W.flag.ordinaryLimit) (𝓝 S.flag.ordinaryLimit) := by
    exact (show Tendsto π (𝓝 W.flag.ordinaryLimit) (𝓝 (π W.flag.ordinaryLimit)) from
      π.continuous.continuousAt).mono_right (le_of_eq (congrArg (fun x : Space S.ordinaryCount => 𝓝 x) lim))
  filter_upwards [near.eventually (op.mem_nhds base),op'.mem_nhds base'] with u hu hu' z hz
  have ordW : packetOrdinaryInput (n := W.ordinaryCount) (k := W.scaleCount) (Fin.append u z) = u :=
    funext fun _ => Fin.append_left _ _ _
  have hnew : (V).flag.backgroundValue (W.oldNode i) (Fin.append u z) = g' u := by
    have read := formula' (Fin.append u z) hz (ordW.symm ▸ hu')
    change (V).flag.backgroundValue (W.oldNode i) (Fin.append u z) =
      g' (packetOrdinaryInput (n := W.ordinaryCount) (k := W.scaleCount) (Fin.append u z)) at read
    rwa [ordW] at read
  have projection : S.priorChartProjection W (Fin.append u z) = Fin.append (π u) (z ∘ W.oldNode) :=
    coordinatePullback_append W.retainedOrdinary W.oldNode u z
  have inside : S.priorChartProjection W (Fin.append u z) ∈ S.flag.chart := hz.2
  rw [projection] at inside
  have ordS : packetOrdinaryInput (n := S.ordinaryCount) (k := S.scaleCount) (Fin.append (π u) (z ∘ W.oldNode)) = π u :=
    funext fun _ => Fin.append_left _ _ _
  have hold := formula (Fin.append (π u) (z ∘ W.oldNode)) inside (ordS.symm ▸ hu)
  rw [ordS] at hold
  calc g' u = (V).flag.backgroundValue (W.oldNode i) (Fin.append u z) := hnew.symm
    _ = S.flag.backgroundValue i (S.priorChartProjection W (Fin.append u z)) :=
      S.retainingPriorChart_old t scales ordinary W next keep i _
    _ = g (π u) := by rw [projection]; exact hold

/-- The further new rows have the same ordinary formula on the original
numerical flag chart. The smaller retained chart suffices to identify
that germ, and the original row data returns it to the whole nearby
part of the further chart. -/
theorem added_of_composite (additionsBase : FloorPlan.additions W W.flag.ordinaryLimit = 0)
    (rows : FloorPlan.Rows W (fun _ _ => True)) (new : Added (P := P) (A := A) C K') : Added (P := Y) (A := B) W K' := by
  intro i fresh dep
  have outside : i ∉ range (C).oldNode := by
    rintro ⟨j,hj⟩
    exact fresh ⟨S.oldNode j,hj⟩
  obtain ⟨g,an,U₀,op,base,formula,real,formal⟩ := new i outside dep
  obtain ⟨f,an',row,_⟩ := rows i fresh dep
  have analytic : AnalyticAt ℝ (f ∘ FloorPlan.additions W) W.flag.ordinaryLimit :=
    (show AnalyticAt ℝ f (FloorPlan.additions W W.flag.ordinaryLimit) by rw [additionsBase]; exact an').comp
      ((FloorPlan.additions W).analyticAt _)
  have same : g =ᶠ[𝓝 W.flag.ordinaryLimit] (f ∘ FloorPlan.additions W) := by
    apply FloorPlan.germ_of_flag (V).flag an analytic
    filter_upwards [op.mem_nhds base,row] with u hu hrow z hz
    have ordW : packetOrdinaryInput (n := W.ordinaryCount) (k := W.scaleCount) (Fin.append u z) = u :=
      funext fun _ => Fin.append_left _ _ _
    have read : (V).flag.backgroundValue i (Fin.append u z) = g u := by
      have eq := formula (Fin.append u z) hz (ordW.symm ▸ hu)
      change (V).flag.backgroundValue i (Fin.append u z) =
        g (packetOrdinaryInput (n := W.ordinaryCount) (k := W.scaleCount) (Fin.append u z)) at eq
      rwa [ordW] at eq
    exact read.symm.trans ((S.retainingPriorChart_new t scales ordinary W next keep i fresh _).trans (hrow z hz.1))
  obtain ⟨U',hU',op',base'⟩ := mem_nhds_iff.mp (same.and row)
  refine ⟨g,an,U',op',base',?_,real,formal⟩
  intro x hx ord
  have h := hU' ord
  have point : x = Fin.append (packetOrdinaryInput x) (fun j => x (Fin.natAdd W.ordinaryCount j)) := Fin.append_castAdd_natAdd.symm
  have inside : Fin.append (packetOrdinaryInput x) (fun j => x (Fin.natAdd W.ordinaryCount j)) ∈ W.flag.chart := point ▸ hx
  have value : W.flag.backgroundValue i x = f (FloorPlan.additions W (packetOrdinaryInput x)) := by
    calc W.flag.backgroundValue i x = W.flag.backgroundValue i (Fin.append (packetOrdinaryInput x) (fun j => x (Fin.natAdd W.ordinaryCount j))) := congrArg _ point
      _ = _ := h.2 _ inside
  exact value.trans h.1.symm

#print axioms prior_ordinary_limit
#print axioms prior_added_row_germ
#print axioms added_of_composite

end Hilbert16.CleanRoom.Refinement

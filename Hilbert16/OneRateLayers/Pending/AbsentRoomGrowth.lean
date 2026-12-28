import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.Retest.FormalArray
/-!
# Absent labels of a layer jet have zero raw jets
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem liftedValue_eq_of_eq {Tag : Type} {d : ℕ} {g k : LiftedFunction Tag d}
    (h : g = k) (r : g.Representative) :
    g.value r = k.value (cast (congrArg LiftedFunction.Representative h) r) := by
  subst h
  rfl

private theorem complexIndependentJet_const_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

/- Proof sketch. Take `K₀ := 0`, `H₀ := ⟨[]⟩` (no comparisons). For an absent label and `z ∈ belowSide` (so `z` in the room, `BandRoom.belowSide_subset_domain`): `hz' : z ∈ (seed i).domain sign _` (`requested_band`); `(hE i).raw_jet` replaces `E' i` by `seed i`; `locally_represented` at `w = z` gives the jet as `complexIndependentJet word (g.value r) (input z)` for the core raw function `g = layerRaw …` (definitional, see `Pending/CentralJetIdentity.lean`). Unfold `layerRaw`: `j.val ≠ 0` skips the root branch, `labelAbsent` selects `zeroLifted`, whose value is `fun _ => 0`; `complexIndependentJet word (fun _ => 0) = fun _ => 0` (induction on `word`, `fderiv_const`). `logPlusNorm 0 = Real.log (max 1 0) = 0 ≤ 0 * _`. -/
/-- The raw jets of the absent labels of a re-evaluated layer jet vanish, so they grow at constant zero. -/
theorem layer_absentRoomGrowth (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' (layerLabelAbsent X C A word) := by
  refine ⟨0, ⟨[]⟩, le_rfl, ?_, ?_⟩
  · intro e he
    simp at he
  · intro i sign j α hl habs word' hword z hz admitted hready
    let label : PacketLabel m := ⟨j.castSucc, α⟩
    have hseed : z ∈ (seed i).domain sign label := by
      rwa [← (hE i).domain]
    have hroot : label.1 ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change j.val = 0 at hv
      exact habs.1 hv
    have habsent : labelAbsent (layerTree X C A word) sign label := habs.2
    let g := (layerCore X C hC A word).raw sign label
    have hraw : g = zeroLifted (FlagLift F) (n + k) := by
      dsimp [g]
      change layerRaw Φ (layerChartData A) word (layerTree X C A word) _ sign label = _
      simp only [layerRaw, if_neg hroot, if_pos habsent]
    have hseedJet : ((seed i).raw sign label).jet word' z = 0 := by
      obtain ⟨W, r, _, hW, _, hlocal⟩ :=
        ((seed i).raw sign label).locally_represented z hseed
      have hjet := (hlocal z ⟨hW, hseed⟩).2 word'
      have hvalue : g.value r = fun _ => (0 : ℂ) := by
        calc
          g.value r = (zeroLifted (FlagLift F) (n + k)).value
              (cast (congrArg LiftedFunction.Representative hraw) r) :=
            liftedValue_eq_of_eq hraw r
          _ = fun _ => (0 : ℂ) := rfl
      calc
        ((seed i).raw sign label).jet word' z =
            complexIndependentJet word' (g.value r) ((T.test i).input z) := hjet
        _ = 0 := by
          rw [hvalue]
          exact congrFun (complexIndependentJet_const_zero word') ((T.test i).input z)
    have hjet : ((E' i).raw sign label).jet word' z = 0 := by
      rw [(hE i).raw_jet sign label word' z hseed]
      exact hseedJet
    rw [hjet]
    simp [logPlusNorm]

end Hilbert16.OneRateLayers

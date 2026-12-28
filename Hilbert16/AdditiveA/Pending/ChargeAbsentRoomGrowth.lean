import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.Retest.FormalArray
/-!
# Absent labels of an additive dispersal have zero raw jets
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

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

/- Proof sketch (port of `OneRateLayers/Pending/AbsentRoomGrowth.lean`). Take `K₀ := 0`, `H₀ := ⟨[]⟩` (no
comparisons). For an absent label (`j.val ≠ 0`, `labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩`) and
`z ∈ belowSide` (so `z` is in the room, `BandRoom.belowSide_subset_domain`): `z ∈ (seed i).domain sign _`
(`requested_band`); `(hE i).raw_jet` replaces `E' i` by `seed i`; `locally_represented` at `w = z` gives the jet as
`complexIndependentJet word' (g.value r) (input z)` for the core raw function `g = additiveRaw …`. Unfold `additiveRaw`
(`ChargeChart.lean`): `α.1 ≠ 0` skips the root branch and `labelAbsent_local` selects `zeroLifted_local`, whose value is
`fun _ => 0`; `complexIndependentJet word' (fun _ => 0) = fun _ => 0` (induction on `word'`, `fderiv_const`);
`logPlusNorm 0 = Real.log (max 1 0) = 0 ≤ 0 * _`. -/
/-- The raw jets of the absent labels of a re-evaluated additive jet vanish, so they grow at
constant zero. Source: `07-regular.tex:528–557`; `06-additive.tex:1209–1300`. -/
theorem additive_absentRoomGrowth (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) (T.test i))
    (hE : ∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (additiveLabelAbsent X G word pd) := by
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
    have habsent : labelAbsent_local (additiveTree X G word pd) sign label := habs.2
    let g := ((additivePrefixJet hmodel X G word pd).toCore
      (additiveMap_nodes_pos hmodel G)).raw sign label
    have hraw : g = zeroLifted_local (FlagLift F) (n + k) := by
      dsimp [g]
      change additiveRaw X (additiveChartData G) word (additiveTree X G word pd)
        pd.raw sign label = _
      simp only [additiveRaw, if_neg hroot, if_pos habsent]
    have hseedJet : ((seed i).raw sign label).jet word' z = 0 := by
      obtain ⟨W, r, _, hW, _, hlocal⟩ :=
        ((seed i).raw sign label).locally_represented z hseed
      have hjet := (hlocal z ⟨hW, hseed⟩).2 word'
      have hvalue : g.value r = fun _ => (0 : ℂ) := by
        calc
          g.value r = (zeroLifted_local (FlagLift F) (n + k)).value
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

end Hilbert16.AdditiveA

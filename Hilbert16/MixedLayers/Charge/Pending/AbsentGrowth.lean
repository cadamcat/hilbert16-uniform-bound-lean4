import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-!
# Absent labels of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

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

/- Proof sketch. As `layer_absentRoomGrowth` (OneRateLayers/Pending/AbsentRoomGrowth.lean): `K₀ := 0`, `H₀ := ⟨[]⟩`; the raw function of
an absent nonroot label is `zeroLifted` (`mixedRaw`), its jets vanish, `logPlusNorm 0 = 0`. -/
/-- The raw jets of the absent labels vanish. -/
theorem MixedChargeChart.absentRoomGrowth (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (X.LabelAbsent array) := by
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
    have habsent : labelAbsent (X.jet array).tree sign label := habs.2
    change labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label at habsent
    let g := ((X.jet array).toCore X.nodes_pos).raw sign label
    have hraw : g = zeroLifted (FlagLift F) (n + k) := by
      dsimp [g]
      change mixedRaw (mixedCentral X.passage X.data word)
        (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign label = _
      simp only [mixedRaw, if_neg hroot, if_pos habsent]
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

end Hilbert16.MixedLayers

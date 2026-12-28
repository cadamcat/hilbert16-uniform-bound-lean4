import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.AbsentGrowth
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-! # Vanishing absent-label jets on evaluation domains -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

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

/-- Absent nonroot raw labels have zero jets throughout their evaluation domains.
As in the equality transport and constant-zero derivative argument of absentRoomGrowth.
The absent nonroot branch of mixedRaw is zeroLifted. Local representation at hz gives its
independent constant-zero jet directly, without a requested-band or re-evaluation premise.
Source: `08-mixed.tex:438–517`; `04-calculus.tex:90–100`. -/
theorem MixedChargeChart.absent_raw_jet_eq_zero_of_mem_domain (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : X.LabelAbsent array sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    ∀ w, (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = 0 := by
  intro word'
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hroot : label.1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = 0 at hv
    exact ha.1 hv
  have habsent : labelAbsent (X.jet array).tree sign label := ha.2
  change labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label at habsent
  let g := ((X.jet array).toCore X.nodes_pos).raw sign label
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    dsimp [g]
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign label = _
    simp only [mixedRaw, if_neg hroot, if_pos habsent]
  obtain ⟨W, r, _, hW, _, hlocal⟩ :=
    (Ev.raw sign label).locally_represented z hz
  have hjet := (hlocal z ⟨hW, hz⟩).2 word'
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (cast (congrArg LiftedFunction.Representative hraw) r) :=
        liftedValue_eq_of_eq hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (Ev.raw sign label).jet word' z =
        complexIndependentJet word' (g.value r) (T.input z) := hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (complexIndependentJet_const_zero word') (T.input z)

end Hilbert16.MixedLayers

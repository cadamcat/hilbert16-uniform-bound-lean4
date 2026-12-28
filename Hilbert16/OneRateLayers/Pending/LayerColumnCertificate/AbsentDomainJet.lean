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
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Absent raw jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Transporting a representative along an equality of lifted functions keeps its value. -/
private theorem absentLiftedValue_eq_of_eq {Tag : Type} {d : ℕ}
    {g k : LiftedFunction Tag d} (h : g = k) (r : g.Representative) :
    g.value r = k.value (cast (congrArg LiftedFunction.Representative h) r) := by
  subst h
  rfl

/-- Every independent jet of the constant zero function is zero. -/
private theorem complexIndependentJet_zero_fun {d : ℕ}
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

/-- Repeat the pointwise argument of layer_absentRoomGrowth with Ev directly and
raw-domain membership. The absent-label predicate gives a non-root absent label,
so layerRaw is zeroLifted. locally_represented gives the jet of the zero
representative; independent jets of zero vanish by induction on the word.
Source: `03-separation.tex:62–76`; `07-regular.tex:449–509`. -/
theorem layerAbsent_jet_eq_zero_of_mem_domain (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : layerLabelAbsent X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z = 0 := by
  intro wd
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hroot : label.1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = 0 at hv
    exact ha.1 hv
  have habsent : labelAbsent (layerTree X C A word) sign label := ha.2
  let g := (layerCore X C hC A word).raw sign label
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    dsimp [g]
    change layerRaw Φ (layerChartData A) word (layerTree X C A word) _ sign label = _
    simp only [layerRaw, if_neg hroot, if_pos habsent]
  obtain ⟨W, r, _, hW, _, hlocal⟩ := (Ev.raw sign label).locally_represented z hz
  have hjet := (hlocal z ⟨hW, hz⟩).2 wd
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (cast (congrArg LiftedFunction.Representative hraw) r) :=
        absentLiftedValue_eq_of_eq hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (Ev.raw sign label).jet wd z =
        complexIndependentJet wd (g.value r) (T.input z) := hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (complexIndependentJet_zero_fun wd) (T.input z)

end Hilbert16.OneRateLayers

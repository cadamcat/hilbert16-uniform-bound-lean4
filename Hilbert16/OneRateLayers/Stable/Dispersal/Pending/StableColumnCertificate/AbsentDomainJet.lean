import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Absent raw jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Transporting a representative along an equality of lifted functions keeps its value. -/
private theorem stableAbsentLiftedValue_eq_of_eq {Tag : Type} {d : ℕ}
    {g k : LiftedFunction Tag d} (h : g = k) (r : g.Representative) :
    g.value r = k.value (cast (congrArg LiftedFunction.Representative h) r) := by
  subst h
  rfl

/-- Every independent jet of the constant zero function is zero. -/
private theorem stableComplexIndependentJet_zero_fun {d : ℕ}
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

/-- Repeat the pointwise argument of stable_absentRoomGrowth with Ev directly and
raw-domain membership. The absent-label predicate gives a non-root absent label,
so stableRaw is zeroLifted. locally_represented gives the jet of the zero
representative; independent jets of zero vanish by induction on the word.
Source: `03-separation.tex:62–76`; `07-regular.tex:449–509`. -/
theorem stableAbsent_jet_eq_zero_of_mem_domain (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (ha : stableLabelAbsent X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z = 0 := by
  intro wd
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hroot : label.1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = 0 at hv
    exact ha.1 hv
  have habsent : labelAbsent (stableTree X C A word) sign label := ha.2
  let g := (stableCore X C hC A word).raw sign label
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    dsimp [g]
    change stableRaw Φ (stableChartData A) word (stableTree X C A word) _ sign label = _
    simp only [stableRaw, if_neg hroot, if_pos habsent]
  obtain ⟨W, r, _, hW, _, hlocal⟩ := (Ev.raw sign label).locally_represented z hz
  have hjet := (hlocal z ⟨hW, hz⟩).2 wd
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (cast (congrArg LiftedFunction.Representative hraw) r) :=
        stableAbsentLiftedValue_eq_of_eq hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (Ev.raw sign label).jet wd z =
        complexIndependentJet wd (g.value r) (T.input z) := hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (stableComplexIndependentJet_zero_fun wd) (T.input z)

end Hilbert16.OneRateLayers

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.Pending.LayerRawLeaf
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Terminal values of stable raw functions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

private lemma stableRaw_leaf_absent_coefficient_zero {m n : ℕ} {b : Space n}
    {T : PacketTree m n b} {sign : Bool} {ν : Space m}
    (h : labelAbsent T sign (PacketLabel.leaf m ν)) :
    (T.array sign).coeff (exponentOfCoordinates m ν) = 0 := by
  change ∃ (j : Fin m) (hj : j.val + 1 = m),
    ν ⟨j.val, by omega⟩ ∉ T.children sign j (fun i => ν ⟨i.val, by omega⟩) at h
  rcases h with ⟨j, hj, hnot⟩
  have hlastIndex : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
  have hprefix : (fun i : Fin j.val => ν ⟨i.val, by omega⟩) =
      PacketLabel.takePrefix ν j := by
    funext i
    apply congrArg ν
    exact Fin.ext rfl
  have hnot' : ν j ∉ T.children sign j (PacketLabel.takePrefix ν j) := by
    simpa only [hlastIndex, hprefix] using hnot
  exact T.absent_leaf sign ν j hnot'

private lemma liftedFunction_value_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

/- Proof sketch. The leaf level is `Fin.last m`, so the root branch is excluded. In the absent case, `PacketTree.absent_leaf` gives a zero coefficient and `flagCoefficient_value_of_eq_zero` gives value zero. Otherwise the level test is `Fin.last m`, its leaf exponent is `ν`, and unfolding `ordinaryCoefficientLift` gives the asserted value. -/
/-- A stable raw function at a terminal label is the chosen holomorphic coefficient of its germ, as a function of the ordinary part. -/
theorem stableRaw_leaf_value (hm : 0 < m) (Φ : StableComplexPassage B) (Y : StableChartData A E)
    (word : List (Fin a)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (ν : Space m) (r) (x : ComplexSpace (n + k))
    (hx : x ∈ (stableRaw Φ Y word T prefixRaw sign (PacketLabel.leaf m ν)).domain r) :
    (stableRaw Φ Y word T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
      (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν))).value
        (complexOrdinaryPart x) := by
  classical
  have hroot : (PacketLabel.leaf m ν).1 ≠ 0 := by
    change (Fin.last m : Fin (m + 1)) ≠ 0
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hval
    omega
  have hlast : (PacketLabel.leaf m ν).1 = Fin.last m := rfl
  by_cases ha : labelAbsent T sign (PacketLabel.leaf m ν)
  ·
    have hraw : stableRaw Φ Y word T prefixRaw sign (PacketLabel.leaf m ν) =
        zeroLifted (FlagLift F) (n + k) := by
      unfold stableRaw
      rw [if_neg hroot, if_pos ha]
    have hc := stableRaw_leaf_absent_coefficient_zero ha
    calc
      (stableRaw Φ Y word T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
          (zeroLifted (FlagLift F) (n + k)).value (hraw ▸ r) x :=
        liftedFunction_value_transport hraw r x
      _ = (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν))).value
          (complexOrdinaryPart x) := by
        rw [flagCoefficient_value_of_eq_zero hc]
        rfl
  ·
    have hleaf : leafExponent (PacketLabel.leaf m ν) hlast = ν := by
      funext i
      rfl
    have hraw : stableRaw Φ Y word T prefixRaw sign (PacketLabel.leaf m ν) =
        ordinaryCoefficientLift
          (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν)))
          (FlagLift F) := by
      unfold stableRaw
      rw [if_neg hroot, if_neg ha, dif_pos hlast, hleaf]
    calc
      (stableRaw Φ Y word T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
          (ordinaryCoefficientLift
            (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν)))
            (FlagLift F)).value (hraw ▸ r) x :=
        liftedFunction_value_transport hraw r x
      _ = (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m ν))).value
          (complexOrdinaryPart x) := rfl

end Hilbert16.OneRateLayers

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
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# One value for every representative of a stable raw function

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Unfold `stableCore` = `(stableJet X C hC A word).toCore _` (FlagChart.lean, `toCore`: `raw := J.raw`),
`stableJet` = `stableRawJet … (stableChartExtension A) (stableChartData A)`, its `raw = stableRaw Φ Y word (stableTree …)
(stablePrefixRaw …)` (StableRawJet.lean) and `stableRawFun` (StableTransitionDefs.lean); split the same `if`s:
root / absent / terminal / `stablePrefixRaw` (whose first branch is `stableCentral`). `stableCentral` and
`ordinaryCoefficientLift` are `ExactZeroCharts.holomorphicLiftedFunction`, whose value is the same function for
every representative; `zeroLifted` has value `0`; the prefix branch has `value := fun _ => stablePrefixValue …`. -/
/-- Every representative of a raw function of the stable jet has the value `stableRawFun`. -/
private theorem stableRaw_value_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

theorem stableCore_raw_value (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (r : ((stableCore X C hC A word).raw sign α).Representative) (x : ComplexSpace (n + k)) :
    ((stableCore X C hC A word).raw sign α).value r x = stableRawFun X C A word sign α x := by
  classical
  let raw := stableRaw Φ (stableChartData A) word (stableTree X C A word)
      (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A)) sign α
  have hraw : raw = (stableCore X C hC A word).raw sign α := rfl
  let r' : raw.Representative := hraw.symm ▸ r
  calc
    _ = raw.value r' x := stableRaw_value_transport hraw.symm r x
    _ = stableRawFun X C A word sign α x := by
      by_cases hroot : α.1 = 0
      · have hcase : raw = stableCentral Φ (stableChartData A) word := by
          unfold raw stableRaw
          rw [if_pos hroot]
        calc
          raw.value r' x = (stableCentral Φ (stableChartData A) word).value
              (hcase ▸ r') x := stableRaw_value_transport hcase r' x
          _ = stableComplexJet Φ C word ((stableChartData A).point x) := rfl
          _ = stableRawFun X C A word sign α x := by simp [stableRawFun, hroot]
      · by_cases habsent : labelAbsent (stableTree X C A word) sign α
        · have hcase : raw = zeroLifted (FlagLift F) (n + k) := by
            unfold raw stableRaw
            rw [if_neg hroot, if_pos habsent]
          calc
            raw.value r' x = (zeroLifted (FlagLift F) (n + k)).value
                (hcase ▸ r') x := stableRaw_value_transport hcase r' x
            _ = 0 := rfl
            _ = stableRawFun X C A word sign α x := by simp [stableRawFun, hroot, habsent]
        · by_cases hterminal : α.1 = Fin.last m
          · have hm : 0 < m := by
              by_contra h
              have hm0 : m = 0 := by omega
              subst m
              apply hroot
              apply Fin.ext
              simpa using congrArg Fin.val hterminal
            let c := flagCoefficient (((stableTree X C A word).array sign).coeff
              (exponentOfCoordinates m (leafExponent α hterminal)))
            have hcase : raw = ordinaryCoefficientLift c (FlagLift F) := by
              unfold raw stableRaw
              rw [if_neg hroot, if_neg habsent, dif_pos hterminal]
            calc
              raw.value r' x = (ordinaryCoefficientLift c (FlagLift F)).value
                  (hcase ▸ r') x := stableRaw_value_transport hcase r' x
              _ = c.value (complexOrdinaryPart x) := rfl
              _ = stableRawFun X C A word sign α x := by
                simp [stableRawFun, hroot, habsent, hterminal, Nat.ne_of_gt hm, c]
          · by_cases hlead : α.1.val ≤ (stableLeadNode A).val
            · let p := stablePrefixRaw X C hC A word (stableChartExtension A)
                (stableChartData A) (stablePrefixSmooth_chartData X C word A) sign α
              have hraw_prefix : raw = p := by
                unfold raw stableRaw
                rw [if_neg hroot, if_neg habsent, dif_neg hterminal]
              have hp : p = stableCentral Φ (stableChartData A) word := by
                dsimp [p, stablePrefixRaw]
                rw [dif_pos hlead]
              have hcase := hraw_prefix.trans hp
              calc
                raw.value r' x = (stableCentral Φ (stableChartData A) word).value
                    (hcase ▸ r') x := stableRaw_value_transport hcase r' x
                _ = stableComplexJet Φ C word ((stableChartData A).point x) := rfl
                _ = stableRawFun X C A word sign α x := by
                  simp [stableRawFun, hroot, habsent, hterminal, hlead]
            · let p := stablePrefixRaw X C hC A word (stableChartExtension A)
                (stableChartData A) (stablePrefixSmooth_chartData X C word A) sign α
              have hraw_prefix : raw = p := by
                unfold raw stableRaw
                rw [if_neg hroot, if_neg habsent, dif_neg hterminal]
              have hafter : (stableLeadNode A).val < α.1.val := by omega
              let q : LiftedFunction (FlagLift F) (n + k) := {
                Representative := FlagLift F
                tag := id
                domain := fun _ => stablePrefixDomain X C word (stableChartData A) α.1.val
                domain_open := fun _ => isOpen_stablePrefixDomain X C word
                  (stableChartData A) α.1.val
                value := fun _ => stablePrefixValue X C word (stableChartData A) α.1.val
                  (Nat.lt_succ_iff.mp α.1.isLt) α.2
                smooth := fun _ => (stablePrefixSmooth_chartData X C word A α.1.val
                  (Nat.lt_succ_iff.mp α.1.isLt) α.2 hafter).of_le le_top
                overlap := fun _ _ _ _ _ => rfl
              }
              have hp : p = q := by
                dsimp [p, stablePrefixRaw]
                rw [dif_neg hlead]
              have hpval (s : p.Representative) : p.value s x =
                  stablePrefixValue X C word (stableChartData A) α.1.val
                    (Nat.lt_succ_iff.mp α.1.isLt) α.2 x := by
                calc
                  p.value s x = q.value (hp ▸ s) x := stableRaw_value_transport hp s x
                  _ = stablePrefixValue X C word (stableChartData A) α.1.val
                      (Nat.lt_succ_iff.mp α.1.isLt) α.2 x := rfl
              calc
                raw.value r' x = p.value (hraw_prefix ▸ r') x :=
                  stableRaw_value_transport hraw_prefix r' x
                _ = stablePrefixValue X C word (stableChartData A) α.1.val
                    (Nat.lt_succ_iff.mp α.1.isLt) α.2 x := hpval _
                _ = stableRawFun X C A word sign α x := by
                  simp [stableRawFun, hroot, habsent, hterminal, hlead]

end Hilbert16.OneRateLayers

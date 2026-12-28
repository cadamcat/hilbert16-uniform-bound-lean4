import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.LayerRawAbsent
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Absent children of stable raw functions vanish

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

private theorem packetChild_fst_ne_zero (j : Fin m) (α : Space j.val) (c : ℝ) :
    (PacketLabel.child j α c).1 ≠ 0 := by
  intro h
  have hcoe := congrArg (fun i : Fin (m + 1) => (i : ℕ)) h
  simp only [PacketLabel.child, Fin.val_zero] at hcoe
  exact Nat.succ_ne_zero _ hcoe

private theorem labelAbsent_of_not_mem_children {T : PacketTree m n b} {sign : Bool}
    {j : Fin m} {α : Space j.val} {c : ℝ} (ha : c ∉ T.children sign j α) :
    labelAbsent T sign (PacketLabel.child j α c) := by
  have hsuff (idx : Fin (j.val + 1)) (pref : Fin j.val → Fin (j.val + 1))
      (hidx : idx.1 = j.val) (hpref : ∀ i, (pref i).1 = (i : ℕ)) :
      (PacketLabel.child j α c).2 idx ∉
        T.children sign j (fun i => (PacketLabel.child j α c).2 (pref i)) := by
    intro hmem
    have hidx' : idx = Fin.last j.val := by
      apply Fin.ext
      rw [hidx, Fin.val_last]
    have hv : (PacketLabel.child j α c).2 idx = c := by
      simp only [PacketLabel.child, hidx', Fin.snoc_last]
    have hp : (fun i => (PacketLabel.child j α c).2 (pref i)) = α := by
      funext i
      have hpi : pref i = Fin.castSucc i := by
        apply Fin.ext
        rw [hpref i, Fin.val_castSucc]
      simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
    rw [hv, hp] at hmem
    exact ha hmem
  unfold labelAbsent
  refine ⟨j, ?_, ?_⟩
  · simp [PacketLabel.child]
  · exact hsuff _ _ rfl (fun _ => rfl)

/- Proof sketch. Unfold `stableRaw`: the root branch is excluded by `child_level_ne_zero`, the absent branch holds by `labelAbsent_child ha`, and `zeroLifted` has value `0`. -/
/-- Stable raw functions vanish at absent children. -/
theorem stableRaw_absent_value (Φ : StableComplexPassage B) (Y : StableChartData A E)
    (word : List (Fin a)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ) (ha : c ∉ T.children sign j α) (r)
    (x : ComplexSpace (n + k)) :
    (stableRaw Φ Y word T prefixRaw sign (PacketLabel.child j α c)).value r x = 0 := by
  have hraw : stableRaw Φ Y word T prefixRaw sign (PacketLabel.child j α c) =
      zeroLifted (FlagLift F) (n + k) := by
    unfold stableRaw
    rw [ite_eq_right (packetChild_fst_ne_zero j α c)]
    rw [ite_eq_left (labelAbsent_of_not_mem_children ha)]
  have transport (g : LiftedFunction (FlagLift F) (n + k))
      (hg : g = zeroLifted (FlagLift F) (n + k)) (r : g.Representative) :
      g.value r x = 0 := by
    subst hg
    rfl
  exact transport _ hraw r

end Hilbert16.OneRateLayers

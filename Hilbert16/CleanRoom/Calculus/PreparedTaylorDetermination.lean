import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
/-! # Taylor determinations on the prepared reading ray
Source: 02-flags.tex:352–364; 04-calculus.tex:46–77,795–812.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The prepared continuation and the reading path give the same Taylor
backgrounds and triangular logarithms over each column past the reading cut. -/
theorem PreparedBeforeData.taylorDetermination_logarithm {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : PreparedBeforeData A reserve nonnegative)
    {i : ι} {z : ℂ} (past : (A.test i).workingAnchor - R.backstep < z.re) (l : Fin m) :
    (taylorDetermination P.reference i).logarithm l z = (taylorDetermination A i).logarithm l z := by
  apply logarithm_eq_of_background (D := taylorDetermination P.reference i)
    (D' := taylorDetermination A i) (j := l) (mem_univ _) (mem_univ _) (congrFun (P.freeLog i) z)
    ?_ l le_rfl
  intro j _
  rw [taylorDetermination_background, taylorDetermination_background]
  change realTaylor R.taylorOrder _ _ _ = realTaylor R.taylorOrder _ _ _
  have near :
      (fun t => ((P.reference.test i).path.referenceBackground t j : ℂ)) =ᶠ[𝓝 z.re]
        (fun t => ((A.test i).path.referenceBackground t j : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds past] with t ht
    exact congrArg (fun x : Space m => (x j : ℂ)) (P.backgrounds i ht)
  unfold realTaylor
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simpa only [realJet, ← iteratedDeriv_eq_iterate] using near.iteratedDeriv_eq a

/-- The barriers at a reading column are unchanged when computed on the
prepared Taylor determination. -/
theorem PreparedBeforeData.taylorDetermination_barrier {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : PreparedBeforeData A reserve nonnegative)
    {i : ι} {z : ℂ} (past : (A.test i).workingAnchor - R.backstep < z.re)
    (l : Fin m) (weight power : ℝ) :
    (taylorDetermination P.reference i).barrier l weight power z =
      (taylorDetermination A i).barrier l weight power z := by
  simp only [BandDetermination.barrier, BandDetermination.scale, P.taylorDetermination_logarithm past]

#print axioms PreparedBeforeData.taylorDetermination_logarithm
#print axioms PreparedBeforeData.taylorDetermination_barrier

end Hilbert16.CleanRoom

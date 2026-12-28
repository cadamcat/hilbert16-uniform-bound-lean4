import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.ActualRequest
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
/-!
# VerticalPhase

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

theorem signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

theorem atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

theorem atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, atHeight_re, signedHeight_atHeight]

def signedPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

theorem hasDerivAt_signedPhase (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain) :
    HasDerivAt (signedPhase geometry sign j l u)
      (fderiv ℝ (fun w => ((geometry.determination sign j).logarithm l w).im)
        (atHeight sign u v) Complex.I) v := by
  let g : ℂ → ℝ := fun w => ((geometry.determination sign j).logarithm l w).im
  have hlog := ((geometry.determination sign j).logarithm_smooth l).contDiffAt
    ((geometry.determination sign j).domain_open.mem_nhds (geometry.domain_inside sign j hv))
  have hg : DifferentiableAt ℝ g (atHeight sign u v) :=
    Complex.imCLM.differentiableAt.comp _ (hlog.differentiableAt (by simp))
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have hatt : HasDerivAt (fun t => atHeight sign u t)
      ((lateralSign sign : ℂ) * Complex.I) v := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hphase := (hg.hasFDerivAt.comp_hasDerivAt v hatt).const_mul (lateralSign sign)
  change HasDerivAt
    (fun t => lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u t)).im)
    _ v
  cases sign <;> simpa [lateralSign, g, map_neg] using hphase

theorem child_label_eq_castSucc {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (t : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) t =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) t⟩ := by
  apply Sigma.ext
  · apply Fin.ext
    simp [PacketLabel.child]
  · simp [PacketLabel.child, heq_eq_eq]


end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate

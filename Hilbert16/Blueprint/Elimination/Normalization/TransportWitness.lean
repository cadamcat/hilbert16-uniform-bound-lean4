import Hilbert16.Blueprint.Elimination.Normalization.RepValueEqOfEq
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `SamePacketFlag.transportWitness`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transport a regime witness across `SamePacketFlag P Q` onto any strictly
increasing subsequence whose points lie in `Q.core.realDomain`. -/
def SamePacketFlag.transportWitness {P Q : RealPacketField Tag F n b}
    (hflag : SamePacketFlag P Q) (A : PacketRegimeWitness P.core)
    (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (hcov : ∀ q, A.point (sub q) ∈ Q.core.realDomain) :
    PacketRegimeWitness Q.core where
  point q := A.point (sub q)
  admissible := hcov
  ordinary_converges := A.ordinary_converges.comp hsub.tendsto_atTop
  flag := A.flag.reindex sub hsub
  flag_saturated := Saturated.reindex A.flag_saturated sub hsub
  flag_scale q i := by
    change A.flag.scale (sub q) i =
      Real.exp (Q.core.realLogarithm (A.point (sub q)) (hcov q) i).value.re
    have hfb : Q.core.firstBand = P.core.firstBand :=
      Fin.ext (Q.core.firstBand_zero.trans P.core.firstBand_zero.symm)
    have hgg : Q.core.logarithm true Q.core.firstBand i =
        P.core.logarithm true P.core.firstBand i := by
      rw [hflag.logarithm, hfb]
    have hagree := rep_value_eq_of_eq hgg (hflag.lift (A.point (sub q)) (hcov q))
      (Q.core.realLogarithm (A.point (sub q)) (hcov q) i)
      (P.core.realLogarithm (A.point (sub q)) (A.admissible (sub q)) i)
    rw [A.flag_scale (sub q) i, hagree]
  flag_background q i := by
    change A.flag.background (sub q) i =
      (Q.core.realBackground (A.point (sub q)) (hcov q) i).value.re
    have hfb : Q.core.firstBand = P.core.firstBand :=
      Fin.ext (Q.core.firstBand_zero.trans P.core.firstBand_zero.symm)
    have hgg : Q.core.background true Q.core.firstBand i =
        P.core.background true P.core.firstBand i := by
      rw [hflag.background, hfb]
    have hagree := rep_value_eq_of_eq hgg (hflag.lift (A.point (sub q)) (hcov q))
      (Q.core.realBackground (A.point (sub q)) (hcov q) i)
      (P.core.realBackground (A.point (sub q)) (A.admissible (sub q)) i)
    rw [A.flag_background (sub q) i, hagree]

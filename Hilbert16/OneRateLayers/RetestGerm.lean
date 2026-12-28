import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Ordinary germs that agree along a retest

An ordinary analytic function of the old ordinary coordinates which, on the
retest domain, depends on the new ordinary coordinates alone through an
analytic function, has as its finite Taylor transport exactly the constant
array of that function. The transport is the formal expansion of the
composite with the actual increment packets, and the two expansions describe
the same function; uniqueness of packet expansions identifies them.

Source: `05-elimination.tex:1038–1051`; `04-calculus.tex:1089–1144`;
`03-separation.tex:222–253`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/-- An ordinary germ that agrees on the retest domain with an ordinary germ of
the new coordinates is transported to that germ. The Taylor transport of `g` is
the expansion, by the calculus of analytic operations on packets, of
`g (ordinary t' + increment)` with the actual increment packets; the constant
array of `g'` is an expansion of the same function, and separation of the
difference identifies them. Source: `05-elimination.tex:1038–1051`;
`04-calculus.tex:1089–1144`; `03-separation.tex:222–253`. -/
theorem retestTransport_flagConstant (R : RetestCoordinates D D') (sign : Bool)
    {g : Space n → ℂ} {g' : Space n' → ℂ} (hg : AnalyticAt ℝ g b) (hg' : AnalyticAt ℝ g' b')
    (hgg : ∀ x ∈ R.domain, g (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
      g' (fun l => x (Fin.castAdd k' l))) :
    retestTransport R sign (flagConstant m g) = flagConstant m' g' := by
  classical
  have h1 : ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
    unfold ordinaryGermAt
    exact dif_pos hg
  have h2 : ordinaryGermAt b' g' = ComplexOrdinaryGerm.ofFun g' hg' := by
    unfold ordinaryGermAt
    exact dif_pos hg'
  have e1 : (flagConstant m g : FlagArray m n b) =
      CoefficientArray.constantHom m _ (ComplexOrdinaryGerm.ofFun g hg) := by
    rw [flagConstant, h1]
  have e2 : (flagConstant m' g' : FlagArray m' n' b') =
      CoefficientArray.constantHom m' _ (ComplexOrdinaryGerm.ofFun g' hg') := by
    rw [flagConstant, h2]
  have key : (fun ν => ((retestTaylor R (fun _ => flagConstant m g)).apply sign ν).germ) =
      (flagConstant m' g' : FlagArray m' n' b').coeff := by
    funext ν
    rw [e1, e2, ← R.germ_invariance sign g g' hg hg' hgg ν]
    rfl
  unfold retestTransport
  rw [key, arrayOfCoeff, dif_pos (flagConstant m' g' : FlagArray m' n' b').prefixLeftFinite]

end Hilbert16.OneRateLayers

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeries
/-! # Replacing band coefficient tails with a function-preserving series -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
    {root : Bool → LiftedFunction Tag (n + k)}

/-- Put new series coefficients under a band root with its fixed formulas. -/
def seriesBandData (BD : BandData C D i hi 0 root) (s : TailSeries C D i hi) :
    BandData C D i hi 0 root where
  children := fun _ => s.support
  children_left_finite := fun _ M => s.left_finite M
  coefficient := fun a => (s.coef a).fn
  tail := fun a => (s.coef a).tail
  tail_keeps := fun a => (s.coef a).keeps
  absent := fun sign a ha => s.absent_value a ha sign
  absent_tail := fun sign a ha ν => by rw [s.absent_array a ha]; rfl
  root_formula := BD.root_formula
  root_independent := BD.root_independent
  first := BD.first

/-- The analytic estimates survive replacement of the coefficient arrays. -/
def seriesBandEstimates (BD : BandData C D i hi 0 root) (s : TailSeries C D i hi)
    (hf : (fun a => (s.coef a).fn) = BD.coefficient)
    (hc : (fun _ : Bool => s.support) = BD.children)
    (Q : BandRootEstimates (graftBand BD)) :
    BandRootEstimates (graftBand (seriesBandData BD s)) :=
  graftBand_estimates BD (seriesBandData BD s) hf hc Q

end Hilbert16.RetestCompatibility.DerivativePassive

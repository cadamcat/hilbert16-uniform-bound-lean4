import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.ExponentialTerms
import Hilbert16.CleanRoom.MonomialTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.SeriesTerms
import Hilbert16.CleanRoom.TailTerms
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
/-! # The retained scale as a product of two determined tails -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.IndependentDerivatives

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C} {p : Fin m}
  {π ρ : Space p.val} {g g' : Bool → LiftedFunction T (n+k)}

theorem AtlasTerms.prefix_cast (A : PacketTailCore C D p π g)
    (ha : AtlasTerms C A.atlas) (eq : π = ρ) :
    AtlasTerms C ((eq ▸ A : PacketTailCore C D p ρ g).atlas) := by
  cases eq
  exact ha

theorem AtlasTerms.replace_root (A : PacketTailCore C D p π g)
    (ha : AtlasTerms C A.atlas) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : Hilbert16.Blueprint.PacketFormula C, LocalPacketFormula C (g' sign) f)
    (root : ∀ sign, HasTerms C sign p.castSucc (g' sign)) :
    AtlasTerms C (congrTailCoreOf A hp hg hind hform).atlas := by
  classical
  intro sign j α
  change HasTerms C sign j (if (⟨j,α⟩ : PacketLabel m) = ⟨p.castSucc,π⟩
    then g' sign else A.atlas.raw sign ⟨j,α⟩)
  split
  · rename_i h
    cases h
    exact root sign
  · exact ha sign j α

/-- At the root use the original determination of the scale. All
other coefficients come from the literal product of the background
exponential and the later monomial.
Source: `04-calculus.tex:245–268,315–354,362–365`. -/
theorem CoefficientTerms.scale (C : PacketCore T F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hd : l ∉ Set.range F.freeNode) : CoefficientTerms (retainedScaleCoef C D p l hp hl hd) := by
  let E := retainedExpCoef C D p hp l
  let M := retainedScaleMonomial C D p l hp hl
  have he : CoefficientTerms E := CoefficientTerms.exponential C D p hp l
  have hm : CoefficientTerms M := CoefficientTerms.monomial C D p hp _ _
  have pay := retainedScaleControl C D p l hp hl
  have product := he.mul hm (fun _ => le_rfl) (fun _ => le_rfl) pay
  change AtlasTerms C (retainedScaleProduct C D p l hp hl hd E.tail M.tail pay).atlas
  unfold retainedScaleProduct
  apply AtlasTerms.replace_root
  · exact AtlasTerms.prefix_cast _ product _
  · exact fun sign => HasTerms.scale C sign p l

theorem SeriesTerms.scale_series (C : PacketCore T F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hd : l ∉ Set.range F.freeNode) : SeriesTerms (retainedScaleSeries C D i hi l hl hd) :=
  SeriesTerms.later (i := i) (hi := hi)
    (CoefficientTerms.scale C D (nextBand i hi) l (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl)) hd)

#print axioms CoefficientTerms.scale
#print axioms SeriesTerms.scale_series

end Hilbert16.CleanRoom.Calculation

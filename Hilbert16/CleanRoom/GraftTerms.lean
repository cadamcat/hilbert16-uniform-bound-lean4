import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.SeriesTerms
import Hilbert16.CleanRoom.TailTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
/-! # Background coefficients and grafting at a selected band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

theorem HasTerms.global {sign : Bool} {j : Fin (m + 1)}
    {f : LiftedFunction T (n+k)} {z : ℂ}
    (all : ∀ t : T, ∃ r : f.Representative, f.tag r = t ∧ f.domain r = Set.univ)
    (value : ∀ r x, f.value r x = z) : HasTerms C sign j f := by
  refine ⟨[],fun x a c _ _ r => ?_⟩
  obtain ⟨s,hs,whole⟩ := all c
  refine ⟨⟨s,whole.symm ▸ mem_univ x,hs⟩,?_⟩
  exact Eventually.of_forall fun y => (value r.representative y).trans (value s y).symm

theorem AtlasTerms.restricted (C : PacketCore T F n b) (l p : Fin m) (π : Space p.val) :
    AtlasTerms C (restrictedAtlas C l p π) := by
  intro sign j α
  have info := restrictedAtlas_spec C l p π
  by_cases onPath : UnderPrefix p π ⟨j,α⟩
  · rw [info.1 sign _ onPath]
    exact HasTerms.background l α
  · exact HasTerms.global (info.2.1 sign _ onPath).1 (info.2.1 sign _ onPath).2

theorem SeriesTerms.background (C : PacketCore T F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) :
    SeriesTerms (backgroundSeries C D i hi l) := by
  intro a
  simp only [backgroundSeries]
  split
  · exact AtlasTerms.restricted C l (nextBand i hi) (childPrefix i a)
  · exact CoefficientTerms.zero _ _ _ _

/-- A graft selects the root germ at the root and a single
coefficient atlas below it. The off-branch zero has a representative
at every determination. Source: `04-calculus.tex:245–268,356–390`. -/
theorem AtlasTerms.graft {π : Space i.val} {root : Bool → LiftedFunction T (n+k)}
    {BD : BandData C D i hi π root} (A : BandAtlas BD)
    (head : ∀ sign, HasTerms C sign i.castSucc (root sign))
    (child : ∀ a, AtlasTerms C (BD.tail a).atlas) :
    AtlasTerms C A.atlas := by
  intro sign j α
  by_cases eq : (⟨j,α⟩ : PacketLabel m) = ⟨i.castSucc,π⟩
  · cases eq
    rw [A.root_eq]
    exact head sign
  by_cases below : ∃ a, InChild i π a ⟨j,α⟩
  · obtain ⟨a,ha⟩ := below
    rw [A.child_raw sign a _ ha]
    exact child a sign j α
  · have other := A.other_raw sign ⟨j,α⟩ eq (not_exists.mp below)
    exact HasTerms.global other.1 other.2

theorem SeriesTerms.graft {root : Bool → LiftedFunction T (n+k)}
    {s : TailSeries C D i hi} (hs : SeriesTerms s)
    (BD : BandData C D i hi 0 root) (head : ∀ sign, HasTerms C sign i.castSucc (root sign)) :
    AtlasTerms C (graftBand (seriesBandData BD s)).atlas :=
  AtlasTerms.graft _ head hs

#print axioms SeriesTerms.graft
#print axioms SeriesTerms.background

end Hilbert16.CleanRoom.Calculation

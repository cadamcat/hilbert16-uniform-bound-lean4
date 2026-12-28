import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestGraftedSeries
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained full formal arrays of implicit tail grafts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

/-- Remove the just extracted owning coordinate from a later-tail
exponent, keeping all other coordinates fixed. -/
def resetOwningExponent {m : ℕ} (j : Fin m) (ν : Retest.FlagExponent m) : Retest.FlagExponent m :=
  exponentOfCoordinates m (Function.update (exponentCoordinates m ν) j 0)

@[simp] theorem resetOwningExponent_coordinates {m : ℕ} (j : Fin m) (ν : Retest.FlagExponent m) :
    exponentCoordinates m (resetOwningExponent j ν) = Function.update (exponentCoordinates m ν) j 0 := by
  rw [resetOwningExponent,exponentCoordinates_ofCoordinates]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B} {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis}

/-- Read the actual recursive coefficient formula of an implicit graft
as a zero-prefix conditional on its full terminal array. -/
theorem ImplicitTailAtlases.graft_reset (A : ImplicitTailAtlases L G)
    (i : L.Index) (j : Fin m) (start : L.start i = j.castSucc) (sign : Bool)
    (ν : Retest.FlagExponent m) :
    ((A.atlas i).tree.array sign).coeff ν =
      if ∀ l : Fin m, l.val < j.val → exponentCoordinates m ν l = 0 then
        ((A.atlas (L.childIndex i j start (exponentCoordinates m ν j))).tree.array sign).coeff
          (resetOwningExponent j ν) else 0 := by
  classical
  split_ifs with prefixZero
  · let γ := exponentCoordinates m ν
    let δ := Function.update γ j 0
    have label : IsLaterTailLabel (owningTailStart j) (PacketLabel.leaf m δ) := by
      refine ⟨j.isLt,?_⟩
      intro l hl
      change l.val < j.val+1 at hl
      change δ l = 0
      by_cases eq : l = j
      · simp [δ,eq]
      · rw [show δ l = γ l from Function.update_of_ne eq _ _]
        exact prefixZero l (by have neq : l.val ≠ j.val := fun h => eq (Fin.ext h); omega)
    have read := A.graft_coefficient i sign j start (γ j) δ label
    have restore : Function.update δ j (γ j) = γ := by
      funext l
      by_cases eq : l = j <;> simp [δ,eq]
    rw [restore,show exponentOfCoordinates m γ = ν from exponentOfCoordinates_coordinates m ν] at read
    exact read
  · by_contra hn
    apply prefixZero
    intro l hl
    exact (A.atlas i).earlier_zero sign ν hn l (by rw [start]; exact hl)

#print axioms ImplicitTailAtlases.graft_reset

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- Extracting the retained owning exponent commutes with the exact
extension of the other exponents by zero. -/
theorem resetOwningExponent_raise (j : Fin E.m) (ν : Retest.FlagExponent E.m) :
    resetOwningExponent (p.node j) (raiseExponent p.node ν) =
      raiseExponent p.node (resetOwningExponent j ν) := by
  classical
  apply (exponentCoordinateEquiv D.m).symm.injective
  change exponentCoordinates D.m _ = exponentCoordinates D.m _
  simp only [resetOwningExponent_coordinates,raiseExponent,exponentCoordinates_ofCoordinates]
  funext l
  by_cases kept : l ∈ range p.node
  · obtain ⟨i,rfl⟩ := kept
    by_cases same : i = j
    · subst i
      simp
    · simp [Function.update_of_ne, same, p.node.injective.ne same,extendScaleCoefficient_old]
  · have ne : l ≠ p.node j := fun eq => kept ⟨j,eq.symm⟩
    rw [Function.update_of_ne ne,extendScaleCoefficient_new _ _ _ kept,extendScaleCoefficient_new _ _ _ kept]

/-- The deletion of a coordinate already in the retained flag cannot
hide a nonzero inserted coordinate. -/
theorem resetOwningExponent_outside (j : Fin E.m) {ν : Retest.FlagExponent D.m}
    (fresh : ν ∉ range (raiseExponent p.node)) :
    resetOwningExponent (p.node j) ν ∉ range (raiseExponent p.node) := by
  rintro ⟨μ,eq⟩
  apply fresh
  apply raiseExponent_of_supported p.node ν
  intro l outside
  have ne : l ≠ p.node j := fun h => outside ⟨j,h.symm⟩
  have z := congrArg (fun z => exponentCoordinates D.m z l) eq
  simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ outside,
    resetOwningExponent_coordinates,Function.update_of_ne ne] using z.symm

/-- Matched actual later tails can be grafted at a retained owning band
and preserve their complete signed formal arrays. -/
theorem graftedResetSeries_of_children (j : Fin E.m)
    (X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b))
    (Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b))
    (old : ℝ → Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b))
    (new : ℝ → Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b))
    (graft₀ : ∀ ν, X.coeff ν = if ∀ q : Fin E.m, q.val < j.val → exponentCoordinates E.m ν q = 0 then
      (old (exponentCoordinates E.m ν j)).coeff (resetOwningExponent j ν) else 0)
    (graft₁ : ∀ ν, Y.coeff ν = if ∀ q : Fin D.m, q.val < (p.node j).val → exponentCoordinates D.m ν q = 0 then
      (new (exponentCoordinates D.m ν (p.node j))).coeff (resetOwningExponent (p.node j) ν) else 0)
    (children : ∀ a, (new a).toHahnSeries = p.reindexSeries (old a).toHahnSeries) :
    Y.toHahnSeries = p.reindexSeries X.toHahnSeries := by
  classical
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.reindexSeries_retained]
    change Y.coeff (raiseExponent p.node μ) = p.coefficientPullback (X.coeff μ)
    rw [graft₀,graft₁]
    by_cases h : ∀ q : Fin E.m, q.val < j.val → exponentCoordinates E.m μ q = 0
    · rw [if_pos h,if_pos ((p.exponent_prefix_zero j μ).mpr h)]
      have rate : exponentCoordinates D.m (raiseExponent p.node μ) (p.node j) = exponentCoordinates E.m μ j := by
        simp [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
      rw [rate,p.resetOwningExponent_raise]
      have eq := congrArg (fun z => z.coeff (raiseExponent p.node (resetOwningExponent j μ)))
        (children (exponentCoordinates E.m μ j))
      rw [p.reindexSeries_retained] at eq
      exact eq
    · rw [if_neg h,if_neg (mt (p.exponent_prefix_zero j μ).mp h),map_zero]
  · rw [p.reindexSeries_new _ kept]
    change Y.coeff ν = 0
    rw [graft₁]
    split_ifs with h
    · have eq := congrArg (fun z => z.coeff (resetOwningExponent (p.node j) ν))
        (children (exponentCoordinates D.m ν (p.node j)))
      rw [p.reindexSeries_new _ (p.resetOwningExponent_outside j kept)] at eq
      exact eq
    · rfl

#print axioms resetOwningExponent_raise
#print axioms graftedResetSeries_of_children

end Hilbert16.CleanRoom.Retention

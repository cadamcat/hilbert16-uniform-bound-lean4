import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # Grafting a retained owning-band coefficient family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.LocalElimination Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- Insertion of zero exponents preserves the zero prefix before each
retained owning band. -/
theorem exponent_prefix_zero (j : Fin E.m) (ν : Retest.FlagExponent E.m) :
    (∀ q : Fin D.m, q.val < (p.node j).val → exponentCoordinates D.m (raiseExponent p.node ν) q = 0) ↔
    (∀ q : Fin E.m, q.val < j.val → exponentCoordinates E.m ν q = 0) := by
  constructor
  · intro h q lt
    have read := h (p.node q) (p.node.strictMono lt)
    simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using read
  · intro h q lt
    by_cases kept : q ∈ range p.node
    · obtain ⟨l,rfl⟩ := kept
      have old : l.val < j.val := p.node.lt_iff_lt.mp lt
      simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using h l old
    · simp [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ kept]

/-- Taking the coefficient at the original owning exponent and grafting
it behind its zero prefix commutes with the retained exponent map. This
uses the full coefficient arrays, including zero-weight child occurrences. -/
theorem graftedSeries_of_coefficients (j : Fin E.m)
    (X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b))
    (Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b))
    (old : ℝ → Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b))
    (new : ℝ → Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b))
    (graft₀ : ∀ ν, X.coeff ν = if ∀ q : Fin E.m, q.val < j.val → exponentCoordinates E.m ν q = 0 then
      (old (exponentCoordinates E.m ν j)).coeff ν else 0)
    (graft₁ : ∀ ν, Y.coeff ν = if ∀ q : Fin D.m, q.val < (p.node j).val → exponentCoordinates D.m ν q = 0 then
      (new (exponentCoordinates D.m ν (p.node j))).coeff ν else 0)
    (coeff : ∀ a, (new a).toHahnSeries = p.reindexSeries (old a).toHahnSeries) :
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
    · rw [if_pos h, if_pos ((p.exponent_prefix_zero j μ).mpr h)]
      have rate : exponentCoordinates D.m (raiseExponent p.node μ) (p.node j) = exponentCoordinates E.m μ j := by
        simp [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
      rw [rate]
      have eq := congrArg (fun z => z.coeff (raiseExponent p.node μ)) (coeff (exponentCoordinates E.m μ j))
      rw [p.reindexSeries_retained] at eq
      exact eq
    · rw [if_neg h, if_neg (mt (p.exponent_prefix_zero j μ).mp h),map_zero]
  · rw [p.reindexSeries_new _ kept]
    change Y.coeff ν = 0
    rw [graft₁]
    split_ifs with h
    · have eq := congrArg (fun z => z.coeff ν) (coeff (exponentCoordinates D.m ν (p.node j)))
      rw [p.reindexSeries_new _ kept] at eq
      exact eq
    · rfl

/-- A new owning band containing only the zero-order coefficient is
transparent to the retained full series when its prefix is already zero. -/
theorem inserted_graft_zero {j : Fin D.m} (fresh : j ∉ range p.node)
    (X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b))
    (Y Z : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b))
    (retained : Z.toHahnSeries = p.reindexSeries X.toHahnSeries)
    (before : ∀ ν, Z.coeff ν ≠ 0 → ∀ q : Fin D.m, q.val < j.val → exponentCoordinates D.m ν q = 0)
    (graft : ∀ ν, Y.coeff ν = if (∀ q : Fin D.m, q.val < j.val → exponentCoordinates D.m ν q = 0) ∧
      exponentCoordinates D.m ν j = 0 then Z.coeff ν else 0) :
    Y.toHahnSeries = p.reindexSeries X.toHahnSeries := by
  classical
  rw [← retained]
  apply HahnSeries.ext
  funext ν
  change Y.coeff ν = Z.coeff ν
  rw [graft]
  by_cases z : Z.coeff ν = 0
  · simp [z]
  · have kept : ν ∈ range (raiseExponent p.node) := by
      by_contra hn
      have eq := congrArg (fun t => t.coeff ν) retained
      rw [p.reindexSeries_new _ hn] at eq
      exact z eq
    obtain ⟨μ,rfl⟩ := kept
    have zero : exponentCoordinates D.m (raiseExponent p.node μ) j = 0 := by
      simp [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ fresh]
    rw [if_pos ⟨before _ z,zero⟩]

/-- The selected dependent symbol is the graft of its actual symbolic
coefficient family, so it remains only to compare that family on the
common owning exponent. -/
theorem symbols_dependent_series_of_coefficients
    {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
    (oldLaw : ComplexDatumLaw C) (newLaw : ComplexDatumLaw C')
    (j : Fin E.m) (dep : j ∉ range E.F.freeNode) (i : Fin (E.n+E.k)) (sign : Bool)
    (hi : j.val + 1 < E.m) (hi' : (p.node j).val + 1 < D.m)
    (coeff : ∀ a,
      (retainedSymbolSeries C' newLaw.choose (p.node j) hi' (p.position i,false)
        (fun q _ slot => retainedOwningTail C' newLaw.choose q slot)
        (retainedLaterSources C' newLaw.choose (p.node j) hi' (p.position i,false))).hahnCoefficient a sign =
        p.reindexSeries ((retainedSymbolSeries C oldLaw.choose j hi (i,false)
          (fun q _ slot => retainedOwningTail C oldLaw.choose q slot)
          (retainedLaterSources C oldLaw.choose j hi (i,false))).hahnCoefficient a sign)) :
    ((Calculation.symbols C' newLaw (p.node j) (p.position i,false)).atlas.tree.array sign).toHahnSeries =
      p.reindexSeries ((Calculation.symbols C oldLaw j (i,false)).atlas.tree.array sign).toHahnSeries := by
  classical
  apply p.graftedSeries_of_coefficients j _ _
    (fun a => ((retainedSymbolSeries C oldLaw.choose j hi (i,false)
      (fun q _ slot => retainedOwningTail C oldLaw.choose q slot)
      (retainedLaterSources C oldLaw.choose j hi (i,false))).coef a).tail.atlas.tree.array sign)
    (fun a => ((retainedSymbolSeries C' newLaw.choose (p.node j) hi' (p.position i,false)
      (fun q _ slot => retainedOwningTail C' newLaw.choose q slot)
      (retainedLaterSources C' newLaw.choose (p.node j) hi' (p.position i,false))).coef a).tail.atlas.tree.array sign)
  · exact retainedSymbols_dependent_array C oldLaw.choose j (i,false) hi dep sign
  · exact retainedSymbols_dependent_array C' newLaw.choose (p.node j) (p.position i,false) hi' (p.dependent j dep) sign
  · exact coeff

#print axioms exponent_prefix_zero
#print axioms graftedSeries_of_coefficients
#print axioms inserted_graft_zero
#print axioms symbols_dependent_series_of_coefficients

end Hilbert16.CleanRoom.Retention

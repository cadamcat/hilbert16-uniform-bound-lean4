import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeArrays
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The constant owning derivative symbols of retained free scales -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected free-node tail has the actual constant symbol as its
zero coefficient, and no other nonzero terminal germ. -/
theorem freeAtlas_series (C : PacketCore Tag F n b) (j : Fin m)
    (slot : ComplexDerivativeSlot (n+k)) {c : ℂ}
    (V : FreeSymbolAtlas C j slot c) (sign : Bool) :
    (V.atlas.tree.array sign).toHahnSeries = HahnSeries.single 0
      (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) := by
  apply HahnSeries.ext
  funext ν
  rw [HahnSeries.coeff_single]
  by_cases zero : ν = 0
  · subst ν
    simp only [if_pos rfl]
    apply Subtype.ext
    have read := (V.atlas.coefficient sign (0 : Space m)).coefficient_germ
    have readZero := read.trans (congrArg (fun e => ((V.atlas.tree.array sign).coeff e).val) (exponentOfCoordinates_zero m))
    change ((V.atlas.tree.array sign).coeff 0).val = ((fun _ : Space n => c) : Germ (𝓝 b) ℂ)
    rw [← readZero]
    apply Germ.coe_eq.mpr
    let a := V.atlas.coefficient sign (0 : Space m)
    have hcont : Continuous (fun t : Space n => fun l => (t l : ℂ)) :=
      continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l)
    have ht : ∀ᶠ t in 𝓝 b, (fun l => (t l : ℂ)) ∈ a.domain :=
      hcont.continuousAt.preimage_mem_nhds (a.domain_open.mem_nhds a.contains_germ)
    filter_upwards [ht] with t ht
    let α := PacketLabel.leaf m (0 : Space m)
    have hα : α ≠ (⟨j.castSucc,0⟩ : PacketLabel m) := by
      intro h
      have hv := congrArg (fun q : PacketLabel m => q.1.val) h
      change m = j.val at hv
      have := j.isLt
      omega
    obtain ⟨r,_,hr⟩ := V.other_cover sign α hα (C.realLift 0)
    let x : ComplexSpace (n+k) := Fin.append (fun l => (t l : ℂ)) 0
    have hx : x ∈ (V.atlas.raw sign α).domain r := by rw [hr]; trivial
    have hz : (V.atlas.raw sign α).value r x = c := by
      have read := V.other_value sign α hα r x
      change _ = (if (0 : Space m) = 0 then c else 0) at read
      rw [if_pos rfl] at read
      exact read
    have hterm := V.atlas.terminal_identity sign (0 : Space m) r x hx
      (by simpa [x,a] using ht)
    simpa [x,a] using hterm.symm.trans hz
  · rw [if_neg zero]
    exact not_ne_iff.mp (fun h => zero (V.array_support sign ν h))

theorem retainedSymbols_free_series (C : PacketCore Tag F n b) (D : PacketData C)
    (l : Fin k) (slot : ComplexDerivativeSlot (n+k)) (sign : Bool) :
    ((retainedSymbols C D (F.freeNode l) slot).atlas.tree.array sign).toHahnSeries =
      HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => freeSymbolValue slot l) analyticAt_const) := by
  let hj : F.freeNode l ∈ range F.freeNode := ⟨l,rfl⟩
  have chosen : hj.choose = l := F.freeNode.injective hj.choose_spec
  change ((retainedOwningTail C D (F.freeNode l) slot).atlas.tree.array sign).toHahnSeries = _
  rw [retainedOwningTail_free C D _ _ hj]
  exact (freeAtlas_series C _ slot (freeSymbolAtlas_exists C _ slot hj.choose hj.choose_spec).some sign).trans
    (congrArg (fun l => HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => freeSymbolValue slot l) analyticAt_const)) chosen)

#print axioms freeAtlas_series
#print axioms retainedSymbols_free_series

end Hilbert16.RetestCompatibility.DerivativePassive

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.LocalElimination
open Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The independent slot derivative of a retained free coordinate is
unchanged when ordinary and free coordinates are inserted. -/
theorem freeSymbolValue_position (i : Fin (E.n+E.k)) (l : Fin E.k) :
    freeSymbolValue (p.position i,false) (p.free l) = freeSymbolValue (i,false) l := by
  induction i using Fin.addCases with
  | left j =>
    simpa only [Retention.position,Fin.addCases_left,freeSymbolValue_ordinary]
  | right j =>
    simp [Retention.position,freeSymbolValue,Pi.single_apply,p.free.injective.eq_iff]

/-- The actual selected owning symbols at retained free nodes always
have matching signed arrays, independently of other chart data. -/
theorem symbols_free_series {C : PacketCore E.Tag E.F E.n E.b}
    {C' : PacketCore D.Tag D.F D.n D.b} (old : ComplexDatumLaw C) (new : ComplexDatumLaw C')
    (i : Fin (E.n+E.k)) (l : Fin E.k) (sign : Bool) :
    ((Calculation.symbols C' new (p.node (E.F.freeNode l)) (p.position i,false)).atlas.tree.array sign).toHahnSeries =
      p.reindexSeries ((Calculation.symbols C old (E.F.freeNode l) (i,false)).atlas.tree.array sign).toHahnSeries := by
  rw [p.freeNode,Calculation.symbols,Calculation.symbols,retainedSymbols_free_series,retainedSymbols_free_series,
    p.freeSymbolValue_position,p.reindexSeries_single,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
  congr 1

#print axioms symbols_free_series

end Hilbert16.CleanRoom.Retention

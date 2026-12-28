import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Additivity of the retest transport
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem arrayOfCoeff_coeff_of_prefixLeftFinite {p : ℕ} {R : Type*} [Ring R]
    (f : FlagExponent p → R) (h : PrefixLeftFinite (Function.support f)) :
    (arrayOfCoeff f).coeff = f := by
  unfold arrayOfCoeff
  split_ifs
  rfl

private theorem complexChartGerm_ext_zero {Context : Type*} {c : Retest.OrdinaryChart Context}
    (x : ComplexChartGerm c) : x.germ = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply ComplexChartGerm.ext
    have hz : (0 : ComplexChartGerm c).germ = 0 := map_zero (ComplexChartGerm.ringEquiv c)
    rw [h, hz]
  · rintro rfl
    exact map_zero (ComplexChartGerm.ringEquiv c)

private theorem complexChartGerm_add_germ {Context : Type*} {c : Retest.OrdinaryChart Context}
    (x y : ComplexChartGerm c) : (x + y).germ = x.germ + y.germ :=
  (ComplexChartGerm.ringEquiv c).map_add x y

private theorem support_germ_eq {Context : Type*} {c : Retest.OrdinaryChart Context} {p : ℕ}
    (g : FlagExponent p → ComplexChartGerm c) :
    Function.support (fun ν => (g ν).germ) = Function.support g := by
  ext ν
  simp only [Function.mem_support]
  exact not_congr (complexChartGerm_ext_zero (g ν))

private theorem retestTransport_coeff (R : RetestCoordinates D D') (sign : Bool) (x : FlagArray m n b) :
    (retestTransport R sign x).coeff = fun ν => ((retestTaylor R (fun _ => x)).apply sign ν).germ := by
  unfold retestTransport
  apply arrayOfCoeff_coeff_of_prefixLeftFinite
  rw [support_germ_eq]
  exact Retest.prefixLeftFinite_coefficientTransport _ _ _ _ _

private theorem retestTransport_coeff_apply (R : RetestCoordinates D D') (sign : Bool)
    (x : FlagArray m n b) (ν : FlagExponent m') :
    (retestTransport R sign x).coeff ν = ((retestTaylor R (fun _ => x)).apply sign ν).germ := by
  rw [retestTransport_coeff]

private theorem pairedArrayInChart_const_add (a c : FlagArray m n b) (sign : Bool) :
    pairedArrayInChart () (fun _ => a + c) sign =
      pairedArrayInChart () (fun _ => a) sign + pairedArrayInChart () (fun _ => c) sign := by
  let ch : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  apply CoefficientArray.ext
  funext ν
  apply ComplexChartGerm.ext
  rw [CoefficientArray.coeff_add]
  change (⟨(a + c).coeff ν⟩ : ComplexChartGerm ch).germ =
    (((⟨a.coeff ν⟩ : ComplexChartGerm ch) + (⟨c.coeff ν⟩ : ComplexChartGerm ch))).germ
  rw [complexChartGerm_add_germ]
  change (a + c).coeff ν = a.coeff ν + c.coeff ν
  rw [CoefficientArray.coeff_add]
  rfl

private theorem raw_series_add (R : RetestCoordinates D D') (a c : FlagArray m n b) (sign : Bool) :
    (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => a + c) sign).toHahnSeries).coeff =
      (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => a) sign).toHahnSeries).coeff +
        (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => c) sign).toHahnSeries).coeff := by
  rw [pairedArrayInChart_const_add, CoefficientArray.toHahnSeries_add, map_add]
  rfl

/- Proof sketch. Coefficientwise by `CoefficientArray.ext` and `retestTaylor_apply_germ`. Insertion is additive (`FlagInsertion.seriesRingHom`), and `Retest.coefficientTransport` is an additive map in the raw coefficients; the raw supports of `a`, `c`, `a + c` differ, so first enlarge all three to the union of the supports (`Retest.coefficientTransport_enlarge_raw` / `coefficientTransport_raw_independent` in `Retest/ArrayTransportAlgebra.lean`), then use `map_add`. -/
/-- The retest transport is additive. -/
theorem retestTransport_add (R : RetestCoordinates D D') (sign : Bool) (a c : FlagArray m n b) :
    retestTransport R sign (a + c) = retestTransport R sign a + retestTransport R sign c := by
  apply CoefficientArray.ext
  funext ν
  rw [CoefficientArray.coeff_add]
  change (retestTransport R sign (a + c)).coeff ν =
    (retestTransport R sign a).coeff ν + (retestTransport R sign c).coeff ν
  rw [retestTransport_coeff_apply, retestTransport_coeff_apply, retestTransport_coeff_apply]
  rw [← complexChartGerm_add_germ]
  congr 1
  let Ta := retestTaylor R (fun _ => a)
  let Tc := retestTaylor R (fun _ => c)
  let Tac := retestTaylor R (fun _ => a + c)
  let hB := Ta.increment_left_finite sign
  let hpos := Ta.increment_positive sign
  let jet := fun (p : FlagExponent m' × List (FlagExponent m')) =>
    coordinateTaylorJet Ta.ordinary (Ta.increment sign) p.2
  let fa := (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => a) sign).toHahnSeries).coeff
  let fc := (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => c) sign).toHahnSeries).coeff
  let fac := (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => a + c) sign).toHahnSeries).coeff
  have h_fac : fac = fa + fc := raw_series_add R a c sign
  let A := Function.support fa ∪ Function.support fc
  have hA : PrefixLeftFinite A := (Ta.raw_left_finite sign).union (Tc.raw_left_finite sign)
  have h_Ta : Ta.apply sign = Retest.coefficientTransport hA hB hpos jet fa := by
    change Retest.coefficientTransport (Ta.raw_left_finite sign) (Ta.increment_left_finite sign)
      (Ta.increment_positive sign) _ fa = _
    exact Retest.coefficientTransport_enlarge_raw (Ta.raw_left_finite sign) hA hB hpos jet fa
      Set.subset_union_left subset_rfl
  have h_Tc : Tc.apply sign = Retest.coefficientTransport hA hB hpos jet fc := by
    change Retest.coefficientTransport (Tc.raw_left_finite sign) (Tc.increment_left_finite sign)
      (Tc.increment_positive sign) _ fc = _
    exact Retest.coefficientTransport_enlarge_raw (Tc.raw_left_finite sign) hA hB hpos jet fc
      Set.subset_union_right subset_rfl
  have h_Tac : Tac.apply sign = Retest.coefficientTransport hA hB hpos jet fac := by
    change Retest.coefficientTransport (Tac.raw_left_finite sign) (Tac.increment_left_finite sign)
      (Tac.increment_positive sign) _ fac = _
    have h_sub : Function.support fac ⊆ A := by
      rw [h_fac]
      exact Function.support_add fa fc
    exact Retest.coefficientTransport_enlarge_raw (Tac.raw_left_finite sign) hA hB hpos jet fac
      h_sub subset_rfl
  have h_add : Tac.apply sign = Ta.apply sign + Tc.apply sign := by
    rw [h_Tac, h_Ta, h_Tc, h_fac]
    exact map_add (Retest.coefficientTransport hA hB hpos jet) fa fc
  exact congr_fun h_add ν

end Hilbert16.OneRateLayers

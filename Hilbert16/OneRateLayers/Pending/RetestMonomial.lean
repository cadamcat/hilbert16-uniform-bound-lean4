import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Shift monomials under the retest transport
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem chartConstant_one {Context : Type*} (c : Retest.OrdinaryChart Context) :
    chartConstant c (1 : ℂ) = 1 := by
  apply ComplexChartGerm.ext
  apply Subtype.ext
  rfl

private theorem complexChartGerm_germ_one {Context : Type*}
    (c : Retest.OrdinaryChart Context) :
    (1 : ComplexChartGerm c).germ = 1 := map_one (ComplexChartGerm.ringEquiv c)

private theorem complexChartGerm_germ_zero {Context : Type*}
    (c : Retest.OrdinaryChart Context) :
    (0 : ComplexChartGerm c).germ = 0 := map_zero (ComplexChartGerm.ringEquiv c)

private theorem complexCoordinateDerivative_one {Context : Type*}
    (c : Retest.OrdinaryChart Context) (i : Fin c.dimension) :
    ComplexChartGerm.coordinateDerivative i (1 : ComplexChartGerm c) = 0 := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
    (1 : ComplexOrdinaryGerm c.point) = 0
  have h : (1 : ComplexOrdinaryGerm c.point) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space c.dimension => (1 : ℂ)) analyticAt_const := by
    apply Subtype.ext
    rfl
  rw [h]
  apply Subtype.ext
  rw [ComplexOrdinaryGerm.directionalDerivative_ofFun]
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply]
  rfl

private theorem complexIteratedJet_one {Context : Type*}
    (c : Retest.OrdinaryChart Context) (word : List (Fin c.dimension)) :
    ComplexChartGerm.iteratedJet word (1 : ComplexChartGerm c) =
      if word = [] then 1 else 0 := by
  induction word with
  | nil => simp [ComplexChartGerm.iteratedJet]
  | cons i word ih =>
      change ComplexChartGerm.coordinateDerivative i
        (ComplexChartGerm.iteratedJet word (1 : ComplexChartGerm c)) = _
      cases word with
      | nil => simp [ComplexChartGerm.iteratedJet, complexCoordinateDerivative_one]
      | cons j tail =>
          rw [ih]
          simp [ComplexChartGerm.iteratedJet]

private theorem coordinateTaylorJet_one {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {q : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray q (ComplexChartGerm c))
    (word : List (Retest.FlagExponent q)) :
    coordinateTaylorJet φ inc word (1 : ComplexChartGerm d) =
      if word = [] then 1 else 0 := by
  classical
  by_cases hword : word = []
  · subst word
    simp [coordinateTaylorJet, ComplexChartMap.weightedJet, ComplexChartGerm.iteratedJet,
      chartConstant_one]
  · unfold coordinateTaylorJet
    change (∑ slots ∈ (Finset.univ : Finset (Fin word.length → Fin d.dimension)),
      ComplexChartMap.weightedJet φ (List.ofFn slots)
        (chartConstant c ((word.length.factorial : ℂ)⁻¹) *
          ∏ i, (inc (slots i)).coeff (word.get i))) 1 = _
    rw [AddMonoidHom.finsetSum_apply]
    rw [if_neg hword]
    change (∑ slots ∈ (Finset.univ : Finset (Fin word.length → Fin d.dimension)),
      ComplexChartMap.weightedJet φ (List.ofFn slots)
        (chartConstant c ((word.length.factorial : ℂ)⁻¹) *
          ∏ i, (inc (slots i)).coeff (word.get i)) 1) = 0
    apply Finset.sum_eq_zero
    intro slots hslots
    have hslots' : List.ofFn slots ≠ [] := by
      intro h
      have hlen : word.length = 0 := by
        simpa using congrArg List.length h
      exact hword (List.length_eq_zero_iff.mp hlen)
    simp [ComplexChartMap.weightedJet, complexIteratedJet_one, hslots']

private theorem coefficientTransport_single_one {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {q : ℕ} {A B : Set (Retest.FlagExponent q)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ x ∈ B, 0 < x) (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray q (ComplexChartGerm c))
    (raw output : Retest.FlagExponent q) (hraw : raw ∈ A) :
    Retest.coefficientTransport hA hB hpos
      (fun p => coordinateTaylorJet φ inc p.2)
      (fun x => if x = raw then (1 : ComplexChartGerm d) else 0) output =
        if output = raw then 1 else 0 := by
  classical
  unfold Retest.coefficientTransport
  change Retest.extractTaylorCoefficient hA hB hpos
    (fun p => coordinateTaylorJet φ inc p.2
      (if p.1 = raw then (1 : ComplexChartGerm d) else 0)) output = _
  unfold Retest.extractTaylorCoefficient
  by_cases hout : output = raw
  · subst output
    let s := (Retest.finite_taylorCoefficientFiber hA hB hpos raw).toFinset
    let f := fun p : Retest.FlagExponent q × List (Retest.FlagExponent q) =>
      coordinateTaylorJet φ inc p.2 (if p.1 = raw then (1 : ComplexChartGerm d) else 0)
    have hsum : (∑ p ∈ s, f p) = f (raw, []) := by
      change ∑ p ∈ s,
        coordinateTaylorJet φ inc p.2
          (if p.1 = raw then (1 : ComplexChartGerm d) else 0) = _
      apply Finset.sum_eq_single (raw, [])
      · intro p hp hne
        have hfiber : p ∈ Retest.taylorCoefficientFiber A B raw := by
          simpa [s] using hp
        by_cases hpr : p.1 = raw
        · have hword : p.2 ≠ [] := by
            intro hnil
            apply hne
            exact Prod.ext (by simpa [hnil] using hfiber.2.2) hnil
          simp [hpr, coordinateTaylorJet_one, hword]
        · simp [hpr]
      · intro hnot
        have hp0 : (raw, []) ∈ s := by
          simp [s, Retest.taylorCoefficientFiber, hraw]
        exact (hnot hp0).elim
    simpa [s, f, coordinateTaylorJet_one] using hsum
  · rw [if_neg hout]
    let s := (Retest.finite_taylorCoefficientFiber hA hB hpos output).toFinset
    let f := fun p : Retest.FlagExponent q × List (Retest.FlagExponent q) =>
      coordinateTaylorJet φ inc p.2 (if p.1 = raw then (1 : ComplexChartGerm d) else 0)
    have hsum : (∑ p ∈ s, f p) = 0 := by
      change ∑ p ∈ s,
        coordinateTaylorJet φ inc p.2
          (if p.1 = raw then (1 : ComplexChartGerm d) else 0) = 0
      apply Finset.sum_eq_zero
      intro p hp
      have hfiber : p ∈ Retest.taylorCoefficientFiber A B output := by
        simpa [s] using hp
      by_cases hpr : p.1 = raw
      · have hword : p.2 ≠ [] := by
          intro hnil
          have hout' : raw = output := by simpa [hpr, hnil] using hfiber.2.2
          exact hout hout'.symm
        simp [hpr, coordinateTaylorJet_one, hword]
      · simp [hpr]
    simpa [s, hout] using hsum

/- Proof sketch. The monomial has the single coefficient `1` at `exponentOfCoordinates m ν` (`CoefficientArray.coeff_single`). Insertion moves it to `R.insertion.map (exponentOfCoordinates m ν)` (`FlagInsertion.coeff_seriesRingHom`, `extendCoefficients` of a single). The weighted jet of the constant germ `1` vanishes on every nonempty word, so the only contribution is the empty word at the inserted exponent with pullback `1`. Rewrite the exponent with `exponentOfCoordinates_coordinates`; conclude with `CoefficientArray.ext` and `retestTaylor_apply_germ`. -/
/-- The retest transport maps a shift monomial to the shift monomial of its inserted exponent. -/
theorem retestTransport_monomial (R : RetestCoordinates D D') (sign : Bool) (ν : Space m) :
    retestTransport R sign (flagMonomial m (b := b) ν) =
      flagMonomial m' (exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m ν))) := by
  classical
  let oldExponent : FlagExponent m := exponentOfCoordinates m ν
  let newExponent : FlagExponent m' := R.insertion.map oldExponent
  let c : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let source : PairedArray m n b := fun _ => flagMonomial m (b := b) ν
  let T := retestTaylor R source
  have hsource (x : FlagExponent m) :
      (pairedArrayInChart () source sign).coeff x =
        if x = oldExponent then (1 : ComplexChartGerm d) else 0 := by
    by_cases hx : x = oldExponent
    · subst x
      apply ComplexChartGerm.ext
      simp [pairedArrayInChart, source, flagMonomial, oldExponent,
        Retest.CoefficientArray.monomial, Retest.CoefficientArray.coeff_single,
        complexChartGerm_germ_one]
    · apply ComplexChartGerm.ext
      simp [pairedArrayInChart, source, flagMonomial, oldExponent, hx,
        Retest.CoefficientArray.monomial, Retest.CoefficientArray.coeff_single,
        complexChartGerm_germ_zero]
  have hinserted :
      R.insertion.extendCoefficients (pairedArrayInChart () source sign).coeff =
        (fun x => if x = newExponent then (1 : ComplexChartGerm d) else 0) := by
    funext x
    classical
    by_cases hx : ∃ y, R.insertion.map y = x
    · obtain ⟨y, rfl⟩ := hx
      change Function.extend R.insertion.map (pairedArrayInChart () source sign).coeff 0
        (R.insertion.map y) = _
      have hinj : Function.Injective R.insertion.map := R.insertion.orderEmbedding.injective
      calc
        _ = (pairedArrayInChart () source sign).coeff y := hinj.extend_apply _ _ y
        _ = if y = oldExponent then (1 : ComplexChartGerm d) else 0 := hsource y
        _ = if R.insertion.map y = newExponent then 1 else 0 := by
          by_cases hy : y = oldExponent
          · subst y
            simp [newExponent]
          · have hmap : R.insertion.map y ≠ newExponent := by
              intro heq
              have heq' : R.insertion.map y = R.insertion.map oldExponent := by
                simpa [newExponent] using heq
              exact hy (R.insertion.orderEmbedding.injective heq')
            simp [hy, hmap]
    · change Function.extend R.insertion.map (pairedArrayInChart () source sign).coeff 0 x = _
      rw [Function.extend_apply' (f := R.insertion.map)
        (pairedArrayInChart () source sign).coeff 0 x hx]
      have hne : x ≠ newExponent := by
        intro heq
        exact hx ⟨oldExponent, by simpa [newExponent] using heq.symm⟩
      simp [hne]
  have hraw : newExponent ∈ T.rawSupport sign := by
    apply T.retained_support sign
    change (R.insertion.seriesRingHom
      (pairedArrayInChart () source sign).toHahnSeries).coeff newExponent ≠ 0
    rw [Retest.FlagInsertion.coeff_seriesRingHom]
    change (R.insertion.extendCoefficients (pairedArrayInChart () source sign).coeff)
      newExponent ≠ 0
    rw [hinserted]
    have h1 : (1 : ComplexChartGerm d) ≠ 0 := by
      intro h
      have hh := congrArg (fun z : ComplexChartGerm d => z.germ.val) h
      exact one_ne_zero hh
    simpa [newExponent] using h1
  have happly (x : FlagExponent m') :
      T.apply sign x = if x = newExponent then (1 : ComplexChartGerm c) else 0 := by
    rw [T.apply_eq_operator]
    change Retest.coefficientTransport (T.raw_left_finite sign)
      (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (R.insertion.extendCoefficients (pairedArrayInChart () source sign).coeff) x = _
    rw [hinserted]
    exact coefficientTransport_single_one (T.raw_left_finite sign)
      (T.increment_left_finite sign) (T.increment_positive sign) T.ordinary
      (T.increment sign) newExponent x hraw
  have hsupport : Function.support (fun x => (T.apply sign x).germ) ⊆ {newExponent} := by
    intro x hx
    change (T.apply sign x).germ ≠ 0 at hx
    rw [happly] at hx
    by_cases hxeq : x = newExponent
    · exact Set.mem_singleton_iff.mpr hxeq
    · have hfalse : False := hx (by
        rw [if_neg hxeq]
        change (0 : ComplexOrdinaryGerm b') = 0
        rfl)
      exact hfalse.elim
  have hprefix : PrefixLeftFinite (Function.support (fun x => (T.apply sign x).germ)) :=
    (PrefixLeftFinite.of_finite (Set.finite_singleton newExponent)).mono hsupport
  have htarget (x : FlagExponent m') :
      (flagMonomial m' (exponentCoordinates m' newExponent)).coeff x =
        if x = newExponent then (1 : ComplexOrdinaryGerm b') else 0 := by
    simp [flagMonomial, newExponent, Retest.CoefficientArray.monomial,
      Retest.CoefficientArray.coeff_single]
  apply CoefficientArray.ext
  funext x
  change (arrayOfCoeff (fun x => (T.apply sign x).germ)).coeff x = _
  rw [arrayOfCoeff, dif_pos hprefix]
  change (T.apply sign x).germ =
    (flagMonomial m' (exponentCoordinates m' newExponent)).coeff x
  rw [happly]
  rw [htarget]
  by_cases hxeq : x = newExponent
  · simp [hxeq, complexChartGerm_germ_one]
  · simp [hxeq, complexChartGerm_germ_zero]

end Hilbert16.OneRateLayers

import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The retest transport commutes with summable germ sums
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem coeff_constantHom_mul_local {p : ℕ} {R₀ : Type*} [Ring R₀]
    (r : R₀) (a : CoefficientArray p R₀) (μ : FlagExponent p) :
    (CoefficientArray.constantHom p R₀ r * a).coeff μ = r * a.coeff μ := by
  rw [← CoefficientArray.single_zero_exponent r, CoefficientArray.coeff_single_mul]
  simp

private theorem coefficientTransport_finsum {ι : Type*}
    {A B : Set (FlagExponent m')}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    {R₀ S₀ : Type*} [AddCommMonoid R₀] [AddCommMonoid S₀]
    (jet : FlagExponent m' × List (FlagExponent m') → R₀ →+ S₀)
    (f : ι → FlagExponent m' → R₀)
    (hf : ∀ μ, {i | f i μ ≠ 0}.Finite) (ν : FlagExponent m') :
    Retest.coefficientTransport hA hB hpos jet (fun μ => ∑ᶠ i, f i μ) ν =
      ∑ᶠ i, Retest.coefficientTransport hA hB hpos jet (f i) ν := by
  classical
  let fiber := Retest.finite_taylorCoefficientFiber hA hB hpos ν
  let raw : Finset (FlagExponent m') := fiber.toFinset.image Prod.fst
  let contributing : Set ι := ⋃ μ ∈ (raw : Set (FlagExponent m')), {i | f i μ ≠ 0}
  have hcontributing : contributing.Finite :=
    raw.finite_toSet.biUnion (fun μ _ => hf μ)
  let indices : Finset ι := hcontributing.toFinset
  let truncated : ι → FlagExponent m' → R₀ :=
    fun i μ => if μ ∈ raw then f i μ else 0
  let K : (FlagExponent m' → R₀) →+ S₀ :=
    { toFun := fun u => Retest.coefficientTransport hA hB hpos jet u ν
      map_zero' := by
        exact congrFun (map_zero (Retest.coefficientTransport hA hB hpos jet)) ν
      map_add' := by
        intro u v
        exact congrFun (map_add (Retest.coefficientTransport hA hB hpos jet) u v) ν }
  have htruncated_support : Function.support truncated ⊆ (indices : Set ι) := by
    intro i hi
    simp only [Function.mem_support] at hi
    by_contra hnot
    apply hi
    funext μ
    by_cases hμ : μ ∈ raw
    · have hz : f i μ = 0 := by
        by_contra hne
        apply hnot
        have hmem : i ∈ contributing := by
          simp only [contributing, Set.mem_iUnion]
          exact ⟨μ, hμ, hne⟩
        exact hcontributing.mem_toFinset.mpr hmem
      simp [truncated, hμ, hz]
    · simp [truncated, hμ]
  have htruncated_finite : Function.HasFiniteSupport truncated :=
    indices.finite_toSet.subset htruncated_support
  have hlocal {u v : FlagExponent m' → R₀}
      (huv : ∀ μ, μ ∈ raw → u μ = v μ) :
      K u = K v := by
    change Retest.extractTaylorCoefficient hA hB hpos
        (fun p => jet p (u p.1)) ν =
      Retest.extractTaylorCoefficient hA hB hpos
        (fun p => jet p (v p.1)) ν
    unfold Retest.extractTaylorCoefficient
    apply Finset.sum_congr rfl
    intro p hp
    have hfp : p ∈ fiber.toFinset := by simpa [fiber] using hp
    have hraw : p.1 ∈ raw := Finset.mem_image.mpr ⟨p, hfp, rfl⟩
    exact congrArg (jet p) (huv p.1 hraw)
  have hsum_local : ∀ μ, μ ∈ raw →
      (∑ᶠ i, truncated i μ) = ∑ᶠ i, f i μ := by
    intro μ hμ
    simp [truncated, hμ]
  have hterm_local (i : ι) :
      K (truncated i) = K (f i) := by
    apply hlocal
    intro μ hμ
    simp [truncated, hμ]
  calc
    K (fun μ => ∑ᶠ i, f i μ) = K (fun μ => ∑ᶠ i, truncated i μ) := by
          exact (hlocal hsum_local).symm
    _ = K (∑ᶠ i, truncated i) := by
          congr 1
          funext μ
          exact (finsum_apply htruncated_finite μ).symm
    _ = ∑ᶠ i, K (truncated i) := K.map_finsum htruncated_finite
    _ = ∑ᶠ i, K (f i) := finsum_congr hterm_local

private theorem coefficientTransport_finiteMembers {ι : Type*}
    {A B : Set (FlagExponent m')}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    {R₀ S₀ : Type*} [AddCommMonoid R₀] [AddCommMonoid S₀]
    (jet : FlagExponent m' × List (FlagExponent m') → R₀ →+ S₀)
    (f : ι → FlagExponent m' → R₀)
    (hf : ∀ μ, {i | f i μ ≠ 0}.Finite) (ν : FlagExponent m') :
    {i | Retest.coefficientTransport hA hB hpos jet (f i) ν ≠ 0}.Finite := by
  classical
  let fiber := Retest.finite_taylorCoefficientFiber hA hB hpos ν
  let raw : Finset (FlagExponent m') := fiber.toFinset.image Prod.fst
  let contributing : Set ι := ⋃ μ ∈ (raw : Set (FlagExponent m')), {i | f i μ ≠ 0}
  have hcontributing : contributing.Finite :=
    raw.finite_toSet.biUnion (fun μ _ => hf μ)
  let K : (FlagExponent m' → R₀) →+ S₀ :=
    { toFun := fun u => Retest.coefficientTransport hA hB hpos jet u ν
      map_zero' := congrFun (map_zero (Retest.coefficientTransport hA hB hpos jet)) ν
      map_add' := fun u v =>
        congrFun (map_add (Retest.coefficientTransport hA hB hpos jet) u v) ν }
  have hlocal {u v : FlagExponent m' → R₀}
      (huv : ∀ μ, μ ∈ raw → u μ = v μ) : K u = K v := by
    change Retest.extractTaylorCoefficient hA hB hpos
        (fun p => jet p (u p.1)) ν =
      Retest.extractTaylorCoefficient hA hB hpos
        (fun p => jet p (v p.1)) ν
    unfold Retest.extractTaylorCoefficient
    apply Finset.sum_congr rfl
    intro p hp
    have hfp : p ∈ fiber.toFinset := by simpa [fiber] using hp
    have hraw : p.1 ∈ raw := Finset.mem_image.mpr ⟨p, hfp, rfl⟩
    exact congrArg (jet p) (huv p.1 hraw)
  apply hcontributing.subset
  intro i hi
  by_contra hnot
  apply hi
  have hzero : ∀ μ, μ ∈ raw → f i μ = 0 := by
    intro μ hμ
    by_contra hne
    apply hnot
    simp only [contributing, Set.mem_iUnion]
    exact ⟨μ, hμ, hne⟩
  calc
    K (f i) = K 0 := hlocal hzero
    _ = 0 := map_zero K

private theorem retestTransport_coeff_commonSupport
    (R : RetestCoordinates D D') (sign : Bool)
    {A : Set (FlagExponent m)} (hA : PrefixLeftFinite A)
    (a : FlagArray m n b) (ha : Function.support a.coeff ⊆ A)
    (ν : FlagExponent m') :
    let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
    let T := retestTaylor R (fun _ => a)
    (retestTransport R sign a).coeff ν =
      (Retest.coefficientTransport (R.insertion.prefixLeftFinite hA)
        (T.increment_left_finite sign) (T.increment_positive sign)
        (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
        (R.insertion.extendCoefficients
          (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ))) ν).germ := by
  classical
  dsimp only
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let T := retestTaylor R (fun _ => a)
  let A' := R.insertion.map '' A
  have hA' : PrefixLeftFinite A' := R.insertion.prefixLeftFinite hA
  have hsource : Function.support
      ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).coeff ⊆ A := by
    intro μ hμ
    apply ha
    by_contra hzero
    have hcoeffZero : a.coeff μ = 0 := by
      by_contra hne
      exact hzero (Function.mem_support.mpr hne)
    apply hμ
    apply ComplexChartGerm.ext
    exact hcoeffZero
  have hraw : Function.support
      (T.insertion.seriesRingHom
        ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).toHahnSeries).coeff
        ⊆ A' := by
    rw [T.insertion.coeff_seriesRingHom, T.insertion.support_extendCoefficients]
    rintro ν ⟨μ, hμ, rfl⟩
    exact ⟨μ, hsource hμ, rfl⟩
  have happlySupport : Function.support (T.apply sign) ⊆
      T.rawSupport sign + (AddSubmonoid.closure (T.incrementSupport sign) :
        Set (FlagExponent m')) := by
    unfold TaylorRetest.apply
    change Function.support (Retest.extractTaylorCoefficient
      (T.raw_left_finite sign) (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2
        ((T.insertion.seriesRingHom
          ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).toHahnSeries).coeff p.1)))
      ⊆ T.rawSupport sign + (AddSubmonoid.closure (T.incrementSupport sign) :
        Set (FlagExponent m'))
    exact Retest.support_extractTaylorCoefficient_subset
      (T.raw_left_finite sign) (T.increment_left_finite sign)
      (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2
        ((T.insertion.seriesRingHom
          ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).toHahnSeries).coeff p.1))
  have hgermSupport : Function.support (fun μ => (T.apply sign μ).germ) ⊆
      Function.support (T.apply sign) := by
    intro μ hμ
    change (T.apply sign μ).germ ≠ 0 at hμ
    change T.apply sign μ ≠ 0
    intro hz
    apply hμ
    rw [hz]
    exact map_zero (ComplexChartGerm.ringEquiv
      ({ context := (), dimension := n', point := b' } : Retest.OrdinaryChart Unit))
  have hclosure : PrefixLeftFinite
      (AddSubmonoid.closure (T.incrementSupport sign) : Set (FlagExponent m')) :=
    (T.increment_left_finite sign).addSubmonoid_closure (T.increment_positive sign)
  have hbound : PrefixLeftFinite
      (T.rawSupport sign + (AddSubmonoid.closure (T.incrementSupport sign) :
        Set (FlagExponent m'))) :=
    (T.raw_left_finite sign).add hclosure
  have houtputSupport : PrefixLeftFinite
      (Function.support (fun μ => (T.apply sign μ).germ)) := by
    exact hbound.mono (hgermSupport.trans happlySupport)
  have hcoeff : (retestTransport R sign a).coeff ν = (T.apply sign ν).germ := by
    change (arrayOfCoeff (fun μ => (T.apply sign μ).germ)).coeff ν = _
    unfold arrayOfCoeff
    rw [dif_pos houtputSupport]
  have hchart : ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).coeff =
      fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ) := by
    funext μ
    rfl
  have hrawCommon : Function.support
      (T.insertion.seriesRingHom
        ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).toHahnSeries).coeff
        ⊆ A' := hraw
  have hrawEq :
      (T.insertion.seriesRingHom
        ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).toHahnSeries).coeff =
        R.insertion.extendCoefficients
          (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ)) := by
    rw [T.insertion.coeff_seriesRingHom]
    change T.insertion.extendCoefficients
      ((pairedArrayInChart () (fun _ => a) : PairedChartArray m d) sign).coeff = _
    rw [hchart]
    rfl
  have hrawBoundCommon : Function.support
      (R.insertion.extendCoefficients
        (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ))) ⊆ A' := by
    rw [← hrawEq]
    exact hraw
  have hrawBoundActual : Function.support
      (R.insertion.extendCoefficients
        (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ))) ⊆ T.rawSupport sign := by
    rw [← hrawEq]
    exact Set.Subset.rfl
  have htransport := Retest.coefficientTransport_raw_independent
    (T.raw_left_finite sign) (R.insertion.prefixLeftFinite hA)
    (T.increment_left_finite sign) (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
    (R.insertion.extendCoefficients
      (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ)))
    hrawBoundActual hrawBoundCommon
  have htransport' :
      (T.apply sign) = Retest.coefficientTransport (R.insertion.prefixLeftFinite hA)
        (T.increment_left_finite sign) (T.increment_positive sign)
        (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
        (R.insertion.extendCoefficients
          (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ))) := by
    funext μ
    unfold TaylorRetest.apply
    rw [T.insertion.coeff_seriesRingHom]
    change Retest.coefficientTransport (T.raw_left_finite sign)
        (T.increment_left_finite sign) (T.increment_positive sign)
        (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
        (T.insertion.extendCoefficients
          (fun μ => (ComplexChartGerm.ringEquiv d).symm (a.coeff μ))) μ = _
    exact congrFun htransport μ
  rw [hcoeff, htransport']

/- Proof sketch. Generalize the proof of `retestTransport_tripleSubstitution`
(OneRateLayers/Pending/RetestTriple.lean). Unfold `retestTransport`, `retestTaylor`,
`TaylorRetest.apply` and `Retest.coefficientTransport`: the transported coefficient at
`ν'` is a finite sum over raw exponents `μ` of the inserted source with `insertion μ ≤ ν'`
(finitely many, since the raw support is prefix left finite and the increment cone is
positive; `Retest.finite_coefficientWords`), each weighted by the Taylor jets of the
increments. By `hM` the union `S` of the supports of the `M i` is prefix left finite and
each `μ` lies in finitely many supports, so for each `ν'` only finitely many `i`
contribute and both sides are the same finite double sum; the raw support of
`germSum c M` lies in `S`. For one `i`, `constantHom (c i) * M i` is transported to
`constantHom (c' i) * retestTransport (M i)` by `retestTransport_mul` and `hc`, and
`(constantHom g * a).coeff ν = g * a.coeff ν` (`Retest.CoefficientArray.coeff_constantHom_mul`). -/
/-- The retest transport commutes with the coefficientwise sum of germ multiples of a
summable family. -/
theorem retestTransport_germSum (R : RetestCoordinates D D') (sign : Bool) {ι : Type*}
    (c : ι → ComplexOrdinaryGerm b) (c' : ι → ComplexOrdinaryGerm b')
    (M : ι → FlagArray m n b) (hM : ArraySummable M)
    (hc : ∀ i, retestTransport R sign (CoefficientArray.constantHom m _ (c i)) =
      CoefficientArray.constantHom m' _ (c' i)) :
    retestTransport R sign (germSum c M) = germSum c' fun i => retestTransport R sign (M i) := by
  classical
  let A : Set (FlagExponent m) := ⋃ i, Function.support (M i).coeff
  have hA : PrefixLeftFinite A := hM.2
  have hMsupport (i : ι) : Function.support (M i).coeff ⊆ A := by
    intro μ hμ
    exact Set.mem_iUnion.mpr ⟨i, hμ⟩
  let N : ι → FlagArray m n b :=
    fun i => CoefficientArray.constantHom m _ (c i) * M i
  have hNsupport (i : ι) : Function.support (N i).coeff ⊆ Function.support (M i).coeff := by
    intro μ hμ
    apply Function.mem_support.mpr
    intro hzero
    apply hμ
    rw [coeff_constantHom_mul_local, hzero, mul_zero]
  have hNiSupport (i : ι) : Function.support (N i).coeff ⊆ A :=
    (hNsupport i).trans (hMsupport i)
  have hNfinite (μ : FlagExponent m) : {i | (N i).coeff μ ≠ 0}.Finite := by
    apply (hM.1 μ).subset
    intro i hi
    exact hNsupport i hi
  let fSource : FlagExponent m → ComplexOrdinaryGerm b :=
    fun μ => ∑ᶠ i, c i * (M i).coeff μ
  have hfSourceSupport : Function.support fSource ⊆ A := by
    intro μ hμ
    by_contra hnot
    have hzero (i : ι) : c i * (M i).coeff μ = 0 := by
      have hMi : (M i).coeff μ = 0 := by
        by_contra hne
        exact hnot (Set.mem_iUnion.mpr ⟨i, Function.mem_support.mpr hne⟩)
      simp [hMi]
    exact hμ (finsum_eq_zero_of_forall_eq_zero hzero)
  have hsourceCoeff : (germSum c M).coeff = fun μ => ∑ᶠ i, (N i).coeff μ := by
    change (arrayOfCoeff fSource).coeff = _
    have harray : (arrayOfCoeff fSource).coeff = fSource := by
      unfold arrayOfCoeff
      rw [dif_pos (hA.mono hfSourceSupport)]
    rw [harray]
    funext μ
    apply finsum_congr
    intro i
    simp [N, coeff_constantHom_mul_local]
  have hsourceSupport : Function.support (germSum c M).coeff ⊆ A := by
    rw [hsourceCoeff]
    intro μ hμ
    by_contra hnot
    have hzero (i : ι) : (N i).coeff μ = 0 := by
      by_contra hne
      exact hnot (hNiSupport i (Function.mem_support.mpr hne))
    exact hμ (finsum_eq_zero_of_forall_eq_zero hzero)

  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let cChart : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let T₀ := retestTaylor R (fun _ => (0 : FlagArray m n b))
  let A' : Set (FlagExponent m') := R.insertion.map '' A
  have hA' : PrefixLeftFinite A' := R.insertion.prefixLeftFinite hA
  let B := T₀.incrementSupport sign
  have hB : PrefixLeftFinite B := T₀.increment_left_finite sign
  have hpos : ∀ β ∈ B, 0 < β := T₀.increment_positive sign
  let jet : FlagExponent m' × List (FlagExponent m') →
      ComplexChartGerm d →+ ComplexChartGerm cChart :=
    fun p => coordinateTaylorJet T₀.ordinary (T₀.increment sign) p.2
  let chart : ComplexOrdinaryGerm b →+ ComplexChartGerm d :=
    (ComplexChartGerm.ringEquiv d).symm.toAddMonoidHom
  let rawFamily : ι → FlagExponent m' → ComplexChartGerm d := fun i μ =>
    R.insertion.extendCoefficients (fun ν => chart ((N i).coeff ν)) μ
  let rawMFamily : ι → FlagExponent m' → ComplexChartGerm d := fun i μ =>
    R.insertion.extendCoefficients (fun ν => chart ((M i).coeff ν)) μ
  have hExtendAt (f : FlagExponent m → ComplexChartGerm d) (μ : FlagExponent m) :
      R.insertion.extendCoefficients f (R.insertion.map μ) = f μ := by
    change Function.extend R.insertion.map f 0 (R.insertion.map μ) = f μ
    exact R.insertion.orderEmbedding.injective.extend_apply _ _ μ
  have hExtendOutside (f : FlagExponent m → ComplexChartGerm d) (μ : FlagExponent m')
      (hμ : μ ∉ Set.range R.insertion.map) :
      R.insertion.extendCoefficients f μ = 0 := by
    change Function.extend R.insertion.map f 0 μ = 0
    exact Function.extend_apply' _ _ _ hμ
  have hrawFinite (μ : FlagExponent m') : {i | rawFamily i μ ≠ 0}.Finite := by
    by_cases hμ : ∃ old, R.insertion.map old = μ
    · obtain ⟨old, rfl⟩ := hμ
      apply (hNfinite old).subset
      intro i hi
      have hvalue : rawFamily i (R.insertion.map old) = chart ((N i).coeff old) :=
        hExtendAt _ old
      change rawFamily i (R.insertion.map old) ≠ 0 at hi
      rw [hvalue] at hi
      change (N i).coeff old ≠ 0
      intro hzero
      apply hi
      rw [hzero]
      exact map_zero chart
    · apply Set.finite_empty.subset
      intro i hi
      have hzero := hExtendOutside (fun ν => chart ((N i).coeff ν)) μ hμ
      exact hi (by simpa [rawFamily] using hzero)
  have hrawSum : R.insertion.extendCoefficients
      (fun μ => chart ((germSum c M).coeff μ)) = fun μ => ∑ᶠ i, rawFamily i μ := by
    funext μ
    by_cases hμ : ∃ old, R.insertion.map old = μ
    · obtain ⟨old, rfl⟩ := hμ
      calc
        R.insertion.extendCoefficients (fun ν => chart ((germSum c M).coeff ν))
            (R.insertion.map old) = chart ((germSum c M).coeff old) := hExtendAt _ old
        _ = chart (∑ᶠ i, (N i).coeff old) := by rw [hsourceCoeff]
        _ = ∑ᶠ i, chart ((N i).coeff old) := chart.map_finsum (hNfinite old)
        _ = ∑ᶠ i, rawFamily i (R.insertion.map old) := by
          apply finsum_congr
          intro i
          change chart ((N i).coeff old) =
            R.insertion.extendCoefficients (fun ν => chart ((N i).coeff ν))
              (R.insertion.map old)
          exact (hExtendAt (fun ν => chart ((N i).coeff ν)) old).symm
    · rw [hExtendOutside _ μ hμ]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro i
      exact hExtendOutside _ μ hμ
  have hrawMFinite (μ : FlagExponent m') : {i | rawMFamily i μ ≠ 0}.Finite := by
    by_cases hμ : ∃ old, R.insertion.map old = μ
    · obtain ⟨old, rfl⟩ := hμ
      apply (hM.1 old).subset
      intro i hi
      have hvalue : rawMFamily i (R.insertion.map old) = chart ((M i).coeff old) :=
        hExtendAt _ old
      change rawMFamily i (R.insertion.map old) ≠ 0 at hi
      rw [hvalue] at hi
      change (M i).coeff old ≠ 0
      intro hzero
      apply hi
      rw [hzero]
      exact map_zero chart
    · apply Set.finite_empty.subset
      intro i hi
      have hzero := hExtendOutside (fun ν => chart ((M i).coeff ν)) μ hμ
      exact hi (by simpa [rawMFamily] using hzero)

  have hFormula (a : FlagArray m n b) (ha : Function.support a.coeff ⊆ A)
      (ν : FlagExponent m') :
      (retestTransport R sign a).coeff ν =
        (Retest.coefficientTransport hA' hB hpos jet
          (R.insertion.extendCoefficients (fun μ => chart (a.coeff μ))) ν).germ := by
    have h := retestTransport_coeff_commonSupport R sign hA a ha ν
    change (retestTransport R sign a).coeff ν =
      (Retest.coefficientTransport hA' hB hpos jet
        (R.insertion.extendCoefficients (fun μ => chart (a.coeff μ))) ν).germ at h
    exact h
  have hMiSupport (i : ι) : Function.support (M i).coeff ⊆ A := hMsupport i
  have hFormulaM (i : ι) (ν : FlagExponent m') :
      (retestTransport R sign (M i)).coeff ν =
        (Retest.coefficientTransport hA' hB hpos jet (rawMFamily i) ν).germ := by
    have h := hFormula (M i) (hMiSupport i) ν
    change (retestTransport R sign (M i)).coeff ν =
      (Retest.coefficientTransport hA' hB hpos jet (rawMFamily i) ν).germ at h
    exact h
  have hKfinite (ν : FlagExponent m') :
      {i | Retest.coefficientTransport hA' hB hpos jet (rawMFamily i) ν ≠ 0}.Finite :=
    coefficientTransport_finiteMembers hA' hB hpos jet rawMFamily hrawMFinite ν
  have hKfiniteN (ν : FlagExponent m') :
      {i | Retest.coefficientTransport hA' hB hpos jet (rawFamily i) ν ≠ 0}.Finite :=
    coefficientTransport_finiteMembers hA' hB hpos jet rawFamily hrawFinite ν
  have hTfinite (ν : FlagExponent m') :
      {i | (retestTransport R sign (M i)).coeff ν ≠ 0}.Finite := by
    apply hKfinite ν |>.subset
    intro i hi
    change Retest.coefficientTransport hA' hB hpos jet (rawMFamily i) ν ≠ 0
    intro hzero
    have hcoeffZero : (retestTransport R sign (M i)).coeff ν = 0 := by
      rw [hFormulaM i ν, hzero]
      exact map_zero (ComplexChartGerm.ringEquiv cChart)
    exact hi hcoeffZero
  let E : Set (FlagExponent m') := A' +
    (AddSubmonoid.closure B : Set (FlagExponent m'))
  have hE : PrefixLeftFinite E := hA'.add (hB.addSubmonoid_closure hpos)
  have hKsupport (i : ι) :
      Function.support (Retest.coefficientTransport hA' hB hpos jet (rawMFamily i)) ⊆ E := by
    unfold Retest.coefficientTransport
    exact Retest.support_extractTaylorCoefficient_subset hA' hB hpos
      (fun p => jet p (rawMFamily i p.1))
  have hTsupport (i : ι) : Function.support (retestTransport R sign (M i)).coeff ⊆ E := by
    intro ν hν
    by_contra hnot
    have hKzero : Retest.coefficientTransport hA' hB hpos jet (rawMFamily i) ν = 0 := by
      by_contra hne
      exact hnot (hKsupport i (Function.mem_support.mpr hne))
    have hcoeffZero : (retestTransport R sign (M i)).coeff ν = 0 := by
      rw [hFormulaM i ν, hKzero]
      exact map_zero (ComplexChartGerm.ringEquiv cChart)
    exact hν hcoeffZero
  have hTM : ArraySummable (fun i => retestTransport R sign (M i)) := by
    refine ⟨hTfinite, hE.mono ?_⟩
    intro ν hν
    rcases Set.mem_iUnion.mp hν with ⟨i, hi⟩
    exact hTsupport i hi
  let fRhs : FlagExponent m' → ComplexOrdinaryGerm b' := fun ν =>
    ∑ᶠ i, c' i * (retestTransport R sign (M i)).coeff ν
  have hfRhsSupport : Function.support fRhs ⊆ E := by
    intro ν hν
    by_contra hnot
    have hzero (i : ι) : c' i * (retestTransport R sign (M i)).coeff ν = 0 := by
      have hMi : (retestTransport R sign (M i)).coeff ν = 0 := by
        by_contra hne
        exact hnot (hTsupport i (Function.mem_support.mpr hne))
      simp [hMi]
    exact hν (finsum_eq_zero_of_forall_eq_zero hzero)
  have hRhsCoeff : (germSum c' fun i => retestTransport R sign (M i)).coeff = fRhs := by
    change (arrayOfCoeff fRhs).coeff = fRhs
    unfold arrayOfCoeff
    rw [dif_pos (hE.mono hfRhsSupport)]
  have hterm (i : ι) :
      retestTransport R sign (N i) =
        CoefficientArray.constantHom m' _ (c' i) * retestTransport R sign (M i) := by
    dsimp [N]
    rw [retestTransport_mul, hc i]
  have htermCoeff (i : ι) (ν : FlagExponent m') :
      (retestTransport R sign (N i)).coeff ν =
        c' i * (retestTransport R sign (M i)).coeff ν := by
    rw [hterm i, coeff_constantHom_mul_local]
  apply CoefficientArray.ext
  funext ν
  rw [hRhsCoeff]
  have hLeft := hFormula (germSum c M) hsourceSupport ν
  change (retestTransport R sign (germSum c M)).coeff ν =
      (Retest.coefficientTransport hA' hB hpos jet
        (R.insertion.extendCoefficients
          (fun μ => chart ((germSum c M).coeff μ))) ν).germ at hLeft
  rw [hrawSum] at hLeft
  calc
    (retestTransport R sign (germSum c M)).coeff ν =
        (Retest.coefficientTransport hA' hB hpos jet
          (fun μ => ∑ᶠ i, rawFamily i μ) ν).germ := hLeft
    _ = ∑ᶠ i, (Retest.coefficientTransport hA' hB hpos jet (rawFamily i) ν).germ := by
      calc
        (Retest.coefficientTransport hA' hB hpos jet
          (fun μ => ∑ᶠ i, rawFamily i μ) ν).germ =
            (∑ᶠ i, Retest.coefficientTransport hA' hB hpos jet (rawFamily i) ν).germ :=
          congrArg (fun x : ComplexChartGerm cChart => x.germ)
            (coefficientTransport_finsum hA' hB hpos jet rawFamily hrawFinite ν)
        _ = ∑ᶠ i, (Retest.coefficientTransport hA' hB hpos jet (rawFamily i) ν).germ :=
          (ComplexChartGerm.ringEquiv cChart).toAddMonoidHom.map_finsum (hKfiniteN ν)
    _ = ∑ᶠ i, (retestTransport R sign (N i)).coeff ν := by
      apply finsum_congr
      intro i
      have h := hFormula (N i) (by
        intro μ hμ
        exact hNiSupport i hμ) ν
      change (retestTransport R sign (N i)).coeff ν =
        (Retest.coefficientTransport hA' hB hpos jet (rawFamily i) ν).germ at h
      exact h.symm
    _ = ∑ᶠ i, c' i * (retestTransport R sign (M i)).coeff ν := by
      apply finsum_congr
      intro i
      exact htermCoeff i ν

end Hilbert16.AdditiveA

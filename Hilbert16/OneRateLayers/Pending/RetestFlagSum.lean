import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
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
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The retest transport of a summable family
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Retest
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem complexChartGerm_mk_eq_zero_iff
    {Context : Type} {c : OrdinaryChart Context} (z : ComplexOrdinaryGerm c.point) :
    (⟨z⟩ : ComplexChartGerm c) = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact congrArg ComplexChartGerm.germ h
  · intro h
    apply ComplexChartGerm.ext
    exact h

private theorem flagSum_coeff_eq {R : Type*} [Ring R] (t : ℕ → CoefficientArray m R)
    (ht : FlagFamilySummable t) (ν : FlagExponent m) :
    (flagSum t).coeff ν = ∑ᶠ p, (t p).coeff ν := by
  classical
  let g : FlagExponent m → R := fun μ => ∑ᶠ p, (t p).coeff μ
  have hsub : Function.support g ⊆ ⋃ p, Function.support (t p).coeff := by
    intro μ hμ
    by_contra hnot
    have hzero : ∀ p, (t p).coeff μ = 0 := by
      intro p
      by_contra hne
      exact hnot (Set.mem_iUnion.mpr ⟨p, hne⟩)
    have hg : g μ = 0 := by
      show ∑ᶠ p, (t p).coeff μ = 0
      rw [finsum_congr hzero, finsum_zero]
    exact hμ hg
  have hplf : PrefixLeftFinite (Function.support g) := ht.1.mono hsub
  unfold flagSum arrayOfCoeff
  rw [dite_eq_left hplf]

private theorem flagSum_support_subset {R : Type*} [Ring R] (t : ℕ → CoefficientArray m R)
    (ht : FlagFamilySummable t) :
    Function.support (flagSum t).coeff ⊆ ⋃ p, Function.support (t p).coeff := by
  intro ν hν
  rw [Function.mem_support] at hν
  by_contra hnot
  have hzero : ∀ p, (t p).coeff ν = 0 := by
    intro p
    by_contra hne
    exact hnot (Set.mem_iUnion.mpr ⟨p, hne⟩)
  rw [flagSum_coeff_eq t ht] at hν
  have hsum : ∑ᶠ p, (t p).coeff ν = 0 := by
    rw [finsum_congr hzero, finsum_zero]
  exact hν hsum

private theorem retestTransport_coeff_eq (R : RetestCoordinates D D') (sign : Bool)
    (a : FlagArray m n b) (ν : FlagExponent m') :
    (retestTransport R sign a).coeff ν =
      ((retestTaylor R (fun _ => a)).apply sign ν).germ := by
  classical
  let T := retestTaylor R (fun _ => a)
  let g : FlagExponent m' → ComplexOrdinaryGerm b' := fun μ => (T.apply sign μ).germ
  have hchart : PrefixLeftFinite (Function.support (T.apply sign)) := by
    simpa only [TaylorRetest.apply] using
      prefixLeftFinite_coefficientTransport (T.raw_left_finite sign)
        (T.increment_left_finite sign) (T.increment_positive sign)
        (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
        (T.insertion.seriesRingHom
          ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries)).coeff
  have hplf : PrefixLeftFinite (Function.support g) := by
    refine hchart.mono ?_
    intro μ hμ hzero
    apply hμ
    change (T.apply sign μ).germ = 0
    rw [hzero]
    exact map_zero (ComplexChartGerm.ringEquiv
      ({context := (), dimension := n', point := b'} : OrdinaryChart Unit))
  unfold retestTransport arrayOfCoeff
  rw [dite_eq_left hplf]

/-- Inserted raw coefficient of one lateral array, before Taylor extraction. -/
private def retestRawCoeff (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) :
    FlagExponent m' → ComplexChartGerm
      ({context := (), dimension := n, point := b} : OrdinaryChart Unit) :=
  (R.insertion.seriesRingHom
    ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries)).coeff

private theorem retestRawCoeff_map (R : RetestCoordinates D D') (sign : Bool)
    (a : FlagArray m n b) (ν : FlagExponent m) :
    retestRawCoeff R sign a (R.insertion.map ν) = ⟨a.coeff ν⟩ := by
  have hinj : Function.Injective R.insertion.map := R.insertion.orderEmbedding.injective
  have hseries := congrFun (R.insertion.coeff_seriesRingHom
    ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries)) (R.insertion.map ν)
  rw [show retestRawCoeff R sign a (R.insertion.map ν) =
      (R.insertion.seriesRingHom
        ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries)).coeff
        (R.insertion.map ν) from rfl, hseries]
  change Function.extend R.insertion.map
      ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries.coeff) 0
      (R.insertion.map ν) = ⟨a.coeff ν⟩
  rw [hinj.extend_apply]
  unfold pairedArrayInChart CoefficientArray.toHahnSeries
  rfl

private theorem retestRawCoeff_of_not_mem_range (R : RetestCoordinates D D') (sign : Bool)
    (a : FlagArray m n b) {ρ : FlagExponent m'} (hρ : ¬ ∃ ν, R.insertion.map ν = ρ) :
    retestRawCoeff R sign a ρ = 0 := by
  have hseries := congrFun (R.insertion.coeff_seriesRingHom
    ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries)) ρ
  rw [show retestRawCoeff R sign a ρ =
      (R.insertion.seriesRingHom
        ((pairedArrayInChart () (fun _ => a) sign).toHahnSeries)).coeff ρ from rfl, hseries]
  dsimp only [FlagInsertion.extendCoefficients]
  exact Function.extend_apply' _ _ ρ hρ

private theorem retestRawCoeff_support (R : RetestCoordinates D D') (sign : Bool)
    (a : FlagArray m n b) :
    Function.support (retestRawCoeff R sign a) =
      R.insertion.map '' Function.support a.coeff := by
  classical
  ext ρ
  constructor
  · intro hρ
    by_cases h : ∃ ν, R.insertion.map ν = ρ
    · obtain ⟨ν, rfl⟩ := h
      rw [Function.mem_support, retestRawCoeff_map] at hρ
      exact ⟨ν, (complexChartGerm_mk_eq_zero_iff
        (c := ({context := (), dimension := n, point := b} : OrdinaryChart Unit))
        (a.coeff ν)).not.mp hρ, rfl⟩
    · rw [Function.mem_support] at hρ
      exact False.elim (hρ (retestRawCoeff_of_not_mem_range R sign a h))
  · rintro ⟨ν, hν, rfl⟩
    rw [Function.mem_support, retestRawCoeff_map]
    exact (complexChartGerm_mk_eq_zero_iff
      (c := ({context := (), dimension := n, point := b} : OrdinaryChart Unit))
      (a.coeff ν)).not.mpr hν

private theorem retestRawCoeff_finite (R : RetestCoordinates D D') (sign : Bool)
    (t : ℕ → FlagArray m n b) (ht : FlagFamilySummable t) (ρ : FlagExponent m') :
    (Function.support (fun p => retestRawCoeff R sign (t p) ρ)).Finite := by
  classical
  by_cases hρ : ∃ ν, R.insertion.map ν = ρ
  · obtain ⟨ν, rfl⟩ := hρ
    refine (ht.2 ν).subset ?_
    intro p hp
    rw [Function.mem_support] at hp
    rw [retestRawCoeff_map] at hp
    exact (complexChartGerm_mk_eq_zero_iff
      (c := ({context := (), dimension := n, point := b} : OrdinaryChart Unit))
      ((t p).coeff ν)).not.mp hp
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact hp (retestRawCoeff_of_not_mem_range R sign (t p) hρ)

private theorem retestRawCoeff_flagSum (R : RetestCoordinates D D') (sign : Bool)
    (t : ℕ → FlagArray m n b) (ht : FlagFamilySummable t) :
    retestRawCoeff R sign (flagSum t) =
      fun ρ => ∑ᶠ p, retestRawCoeff R sign (t p) ρ := by
  classical
  funext ρ
  by_cases hρ : ∃ ν, R.insertion.map ν = ρ
  · obtain ⟨ν, rfl⟩ := hρ
    rw [retestRawCoeff_map, flagSum_coeff_eq t ht]
    let chart : OrdinaryChart Unit := {context := (), dimension := n, point := b}
    have hmk :
        (⟨∑ᶠ p, (t p).coeff ν⟩ : ComplexChartGerm chart) =
          ∑ᶠ p, (⟨(t p).coeff ν⟩ : ComplexChartGerm chart) :=
      (ComplexChartGerm.ringEquiv chart).symm.toAddMonoidHom.map_finsum
        (ht.2 ν)
    rw [hmk]
    refine finsum_congr ?_
    intro p
    exact (retestRawCoeff_map R sign (t p) ν).symm
  · rw [retestRawCoeff_of_not_mem_range R sign (flagSum t) hρ]
    exact ((finsum_congr fun p => retestRawCoeff_of_not_mem_range R sign (t p) hρ).trans
      finsum_zero).symm

private theorem retestTaylor_fields_indep (R : RetestCoordinates D D')
    (s₁ s₂ : PairedArray m n b) :
    (retestTaylor R s₁).ordinary = (retestTaylor R s₂).ordinary ∧
      (retestTaylor R s₁).increment = (retestTaylor R s₂).increment ∧
      (retestTaylor R s₁).incrementSupport = (retestTaylor R s₂).incrementSupport := by
  unfold retestTaylor
  exact ⟨rfl, rfl, rfl⟩

/-- Taylor extraction over a fixed fiber commutes with a pointwise finite sum of raw
coefficients. -/
private theorem extractTaylorCoefficient_finsum {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    {A B : Set (FlagExponent m')} (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent m' × List (FlagExponent m') → R →+ S)
    (c : ℕ → FlagExponent m' → R)
    (hc : ∀ ρ, (Function.support (fun p => c p ρ)).Finite) (μ : FlagExponent m') :
    extractTaylorCoefficient hA hB hpos (fun w => jet w (∑ᶠ p, c p w.1)) μ =
      ∑ᶠ p, extractTaylorCoefficient hA hB hpos (fun w => jet w (c p w.1)) μ := by
  classical
  unfold extractTaylorCoefficient
  let fiber := (finite_taylorCoefficientFiber hA hB hpos μ).toFinset
  have hjet : ∀ w, jet w (∑ᶠ p, c p w.1) = ∑ᶠ p, jet w (c p w.1) := by
    intro w
    exact (jet w).map_finsum (hc w.1)
  rw [Finset.sum_congr rfl (fun w _ => hjet w)]
  refine sum_finsum_comm fiber (fun w p => jet w (c p w.1)) ?_
  intro w _hw
  refine (hc w.1).subset ?_
  intro p hp hzero
  apply hp
  change (jet w) (c p w.1) = 0
  rw [show c p w.1 = 0 from hzero, map_zero]

private theorem retestApply_eq_transport (R : RetestCoordinates D D') (sign : Bool)
    (a ref : FlagArray m n b) {A : Set (FlagExponent m')} (hA : PrefixLeftFinite A)
    (hsub : Function.support (retestRawCoeff R sign a) ⊆ A) :
    (retestTaylor R (fun _ => a)).apply sign =
      coefficientTransport hA
        ((retestTaylor R (fun _ => ref)).increment_left_finite sign)
        ((retestTaylor R (fun _ => ref)).increment_positive sign)
        (fun p => coordinateTaylorJet (retestTaylor R (fun _ => ref)).ordinary
          ((retestTaylor R (fun _ => ref)).increment sign) p.2)
        (retestRawCoeff R sign a) := by
  classical
  let Ta := retestTaylor R (fun _ => a)
  let Tref := retestTaylor R (fun _ => ref)
  have hfields := retestTaylor_fields_indep R (fun _ => a) (fun _ => ref)
  have hrawSet : Ta.rawSupport sign = Function.support (retestRawCoeff R sign a) := by
    unfold Ta retestRawCoeff retestTaylor
    rfl
  have hrawSub : Ta.rawSupport sign ⊆ A := by
    rw [hrawSet]
    exact hsub
  have hown : Ta.apply sign =
      coefficientTransport (Ta.raw_left_finite sign) (Ta.increment_left_finite sign)
        (Ta.increment_positive sign)
        (fun p => coordinateTaylorJet Ta.ordinary (Ta.increment sign) p.2)
        (retestRawCoeff R sign a) := by
    unfold TaylorRetest.apply retestRawCoeff Ta
    rfl
  have henlarge := coefficientTransport_enlarge_raw (Ta.raw_left_finite sign) hA
    (Ta.increment_left_finite sign) (Ta.increment_positive sign)
    (fun p => coordinateTaylorJet Ta.ordinary (Ta.increment sign) p.2)
    (retestRawCoeff R sign a) hrawSub (by rw [hrawSet])
  rw [hown, henlarge]
  -- `ordinary`, `increment` and `incrementSupport` ignore the source array, so the
  -- transported jets and their finiteness proofs agree definitionally.
  have _hfields := hfields
  rfl

/- Proof sketch. Coefficientwise (`CoefficientArray.ext`). By `ht`, `flagSum t` is `⟨fun ν => ∑ᶠ p, (t p).coeff ν, _⟩` (`arrayOfCoeff`, `dif_pos`: its support lies in `⋃ p, support (t p).coeff`, `PrefixLeftFinite.mono`); likewise for the transported family by `ht'`. The transport at an exponent `μ` (`retestTransport`, `TaylorRetest.apply`, `Retest.coefficientTransport`) is a finite sum over the finitely many decompositions `μ = insertion.map ν + κ` (`κ` a finite sum of increment exponents, all strictly positive; finiteness from prefix left finiteness of the raw and increment supports, as for `Retest.coefficientTransport`) of additive maps (`coordinateTaylorJet`, additive in the source coefficient) applied to the source coefficient at `ν`. The relevant `ν` range over a finite set depending only on `μ` and the union of the supports; on it only finitely many `p` have `(t p).coeff ν ≠ 0` (`ht.2`). Exchange the finite sum over decompositions with `∑ᶠ p` (`finsum_mem` / `finsum_comm` on finite supports, additivity of each summand). The same decomposition set computes each `retestTransport R sign (t p)` at `μ` (its raw support lies in the union). -/
/-- The retest transport commutes with the coefficientwise sum of a summable family.
Source: `04-calculus.tex:1089–1144`; `05-elimination.tex:1038–1051`. -/
theorem retestTransport_flagSum (R : RetestCoordinates D D') (sign : Bool) (t : ℕ → FlagArray m n b)
    (ht : FlagFamilySummable t) (ht' : FlagFamilySummable fun p => retestTransport R sign (t p)) :
    retestTransport R sign (flagSum t) = flagSum fun p => retestTransport R sign (t p) := by
  classical
  apply CoefficientArray.ext
  funext μ
  rw [retestTransport_coeff_eq R sign (flagSum t) μ, flagSum_coeff_eq _ ht' μ]
  rw [finsum_congr (fun p => retestTransport_coeff_eq R sign (t p) μ)]
  let A : Set (FlagExponent m') := ⋃ p, Function.support (retestRawCoeff R sign (t p))
  have hAeq : A = R.insertion.map '' (⋃ p, Function.support (t p).coeff) := by
    ext ρ
    constructor
    · intro hρ
      rw [Set.mem_iUnion] at hρ
      rcases hρ with ⟨p, hρ⟩
      rw [retestRawCoeff_support] at hρ
      rcases hρ with ⟨ν, hν, rfl⟩
      exact ⟨ν, Set.mem_iUnion.mpr ⟨p, hν⟩, rfl⟩
    · rintro ⟨ν, hν, rfl⟩
      rw [Set.mem_iUnion] at hν
      rcases hν with ⟨p, hν⟩
      rw [Set.mem_iUnion]
      exact ⟨p, (retestRawCoeff_support R sign (t p)).symm ▸ ⟨ν, hν, rfl⟩⟩
  have hA : PrefixLeftFinite A := by
    rw [hAeq]
    exact R.insertion.prefixLeftFinite ht.1
  have hsubS : Function.support (retestRawCoeff R sign (flagSum t)) ⊆ A := by
    rw [retestRawCoeff_support, hAeq]
    exact Set.image_mono (flagSum_support_subset t ht)
  let jet := fun w : FlagExponent m' × List (FlagExponent m') =>
    coordinateTaylorJet (retestTaylor R (fun _ => flagSum t)).ordinary
      ((retestTaylor R (fun _ => flagSum t)).increment sign) w.2
  let hB := (retestTaylor R (fun _ => flagSum t)).increment_left_finite sign
  let hposB := (retestTaylor R (fun _ => flagSum t)).increment_positive sign
  have hS : (retestTaylor R (fun _ => flagSum t)).apply sign μ =
      extractTaylorCoefficient hA hB hposB
        (fun w => jet w (retestRawCoeff R sign (flagSum t) w.1)) μ := by
    simpa [jet, hB, hposB, coefficientTransport] using
      congrFun (retestApply_eq_transport R sign (flagSum t) (flagSum t) hA hsubS) μ
  have hp : ∀ p, (retestTaylor R (fun _ => t p)).apply sign μ =
      extractTaylorCoefficient hA hB hposB
        (fun w => jet w (retestRawCoeff R sign (t p) w.1)) μ := by
    intro p
    have hsubp : Function.support (retestRawCoeff R sign (t p)) ⊆ A :=
      Set.subset_iUnion (fun q => Function.support (retestRawCoeff R sign (t q))) p
    simpa [jet, hB, hposB, coefficientTransport] using
      congrFun (retestApply_eq_transport R sign (t p) (flagSum t) hA hsubp) μ
  have hsum := extractTaylorCoefficient_finsum hA hB hposB jet
    (fun p => retestRawCoeff R sign (t p)) (fun ρ => retestRawCoeff_finite R sign t ht ρ) μ
  rw [hS]
  rw [retestRawCoeff_flagSum R sign t ht]
  rw [hsum]
  rw [finsum_congr (fun p => congrArg ComplexChartGerm.germ (hp p))]
  exact (ComplexChartGerm.ringEquiv
    ({context := (), dimension := n', point := b'} : OrdinaryChart Unit)).toAddMonoidHom.map_finsum_of_injective
    (ComplexChartGerm.ringEquiv
      ({context := (), dimension := n', point := b'} : OrdinaryChart Unit)).injective
    _

end Hilbert16.OneRateLayers

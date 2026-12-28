import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
/-! # The finite Taylor extraction along the identity retest -/

noncomputable section

namespace Hilbert16.Blueprint

private def identityOrdinaryChartMap (c : Retest.OrdinaryChart Unit) :
    Retest.OrdinaryChartMap c c :=
  { toFun := id, analytic := analyticAt_id, map_point := rfl }

private theorem complexChartPullback_id (c : Retest.OrdinaryChart Unit) :
    ComplexChartMap.pullback (identityOrdinaryChartMap c) = RingHom.id _ := by
  apply RingHom.ext
  intro f
  rcases f.germ.property with ⟨g, hg, hga⟩
  have hf : f = ComplexChartGerm.ofFun g hga :=
    ComplexChartGerm.ext (Subtype.ext hg.symm)
  rw [hf]
  rfl

private theorem coordinateTaylorJet_id_nil {c : Retest.OrdinaryChart Unit} {m : ℕ}
    (increment : Fin c.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) :
    coordinateTaylorJet (identityOrdinaryChartMap c) increment [] =
      AddMonoidHom.id _ := by
  classical
  apply AddMonoidHom.ext
  intro f
  have hconst : chartConstant c 1 = 1 := by
    apply ComplexChartGerm.ext
    rfl
  simp [coordinateTaylorJet, hconst, ComplexChartMap.weightedJet,
    ComplexChartGerm.iteratedJet, complexChartPullback_id]

private theorem coefficientTransport_empty_increments
    {m : ℕ} {R : Type} [AddCommMonoid R] {A B : Set (Retest.FlagExponent m)}
    (hA : Retest.PrefixLeftFinite A) (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (hBempty : B = ∅)
    (jet : Retest.FlagExponent m × List (Retest.FlagExponent m) → R →+ R)
    (hjetNil : ∀ μ, jet (μ, []) = AddMonoidHom.id R)
    (a : Retest.FlagExponent m → R) (ha : Function.support a ⊆ A) :
    Retest.coefficientTransport hA hB hpos jet a = a := by
  classical
  funext g
  change Retest.extractTaylorCoefficient hA hB hpos
      (fun p => jet p (a p.1)) g = a g
  unfold Retest.extractTaylorCoefficient
  calc
    _ = (fun p => jet p (a p.1)) (g, []) := by
      apply Finset.sum_eq_single (g, [])
      · intro p hp hne
        have hfiber : p ∈ Retest.taylorCoefficientFiber A B g := by simpa using hp
        rcases p with ⟨raw, word⟩
        have hword : word = [] := by
          cases word with
          | nil => rfl
          | cons first rest =>
            have hfirst : first ∈ B := hfiber.2.1 first (by simp)
            rw [hBempty] at hfirst
            exact False.elim hfirst
        subst word
        have hraw : raw = g := by simpa using hfiber.2.2
        subst raw
        exact False.elim (hne rfl)
      · intro hnot
        have hzero : a g = 0 := by
          by_contra hne
          apply hnot
          have hgA : g ∈ A := ha (by simpa using hne)
          have hfiber : (g, []) ∈ Retest.taylorCoefficientFiber A B g := by
            simp [Retest.taylorCoefficientFiber, hgA]
          simpa using hfiber
        simp [hzero]
    _ = a g := by simpa using congrArg (fun f : R →+ R => f (a g)) (hjetNil g)

/- Sketch. source: `04-calculus.tex:1089–1118` (unused inserted levels contribute identity
transitions; a pullback along the identity with zero strict increments is the identity);
`05-elimination.tex:1038–1051`.
idea: unfold `retestExtraction` and `TaylorRetest.apply` (`TaylorRetest.lean:64–69`): the
coefficient transport of the inserted source series along the Taylor jets of the identity
ordinary map with zero increment arrays. With `hzero` every increment array is `0`, so only
the order-zero Taylor term survives (`Retest.taylorTransportHom_zero_increments_coeff`,
Retest/TaylorExtraction.lean:171; `taylorTransportHom_zero_increments_eq_coefficientMap`,
Retest/RawTaylorComposition.lean:54); the identity ordinary map pulls each germ back to
itself, and `hins` makes `insertion.seriesRingHom` the identity on coefficients.
constants: none. -/
/-- Along an insertion that fixes every exponent, the identity ordinary map and zero
increment arrays, the finite Taylor extraction of a paired array is that array.
Source: `04-calculus.tex:1089–1118`; `05-elimination.tex:1038–1051`. -/
theorem retestExtraction_identity_apply {m n : ℕ} {b : Space n}
    (insertion : Retest.FlagInsertion m m) (hins : ∀ ν, insertion.map ν = ν)
    (increment : Fin n → PairedArray m n b)
    (positive : ∀ j sign ν, ν ≤ 0 → (increment j sign).coeff ν = 0)
    (hzero : ∀ j, (increment j).IsZero) (source : PairedArray m n b)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    (retestExtraction insertion (fun x => x) analyticAt_id rfl increment positive
      source).apply sign ν = (pairedArrayInChart () source sign).coeff ν := by
  let T := retestExtraction insertion (fun x => x) analyticAt_id rfl increment positive source
  have hordinary : T.ordinary = identityOrdinaryChartMap
      ({ context := (), dimension := n, point := b } : Retest.OrdinaryChart Unit) := rfl
  have hinc (j : Fin n) (μ : Retest.FlagExponent m) :
      (T.increment sign j).coeff μ = 0 := by
    apply ComplexChartGerm.ext
    exact hzero j sign μ
  have hBempty : T.incrementSupport sign = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro μ hμ
    change μ ∈ ⋃ j ∈ (Set.univ : Set (Fin n)),
      Function.support (T.increment sign j).coeff at hμ
    simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support] at hμ
    rcases hμ with ⟨j, hj⟩
    exact hj (hinc j μ)
  have hjetNil (μ : Retest.FlagExponent m) :
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2) (μ, []) =
        AddMonoidHom.id (ComplexChartGerm
          ({ context := (), dimension := n, point := b } : Retest.OrdinaryChart Unit)) := by
    rw [hordinary]
    exact coordinateTaylorJet_id_nil _
  have hcoeff :
      (T.insertion.seriesRingHom (pairedArrayInChart () source sign).toHahnSeries).coeff =
        (pairedArrayInChart () source sign).coeff := by
    rw [Retest.FlagInsertion.coeff_seriesRingHom]
    funext μ
    change Function.extend insertion.map (pairedArrayInChart () source sign).coeff 0 μ = _
    calc
      Function.extend insertion.map (pairedArrayInChart () source sign).coeff 0 μ =
          Function.extend insertion.map (pairedArrayInChart () source sign).coeff 0
            (insertion.map μ) := by rw [hins μ]
      _ = (pairedArrayInChart () source sign).coeff μ :=
        insertion.orderEmbedding.injective.extend_apply _ _ μ
  change (Retest.coefficientTransport (T.raw_left_finite sign)
      (T.increment_left_finite sign) (T.increment_positive sign)
      (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (T.insertion.seriesRingHom (pairedArrayInChart () source sign).toHahnSeries).coeff) ν = _
  rw [coefficientTransport_empty_increments (T.raw_left_finite sign)
    (T.increment_left_finite sign) (T.increment_positive sign) hBempty
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
    hjetNil _ (T.retained_support sign)]
  exact congrFun hcoeff ν

end Hilbert16.Blueprint

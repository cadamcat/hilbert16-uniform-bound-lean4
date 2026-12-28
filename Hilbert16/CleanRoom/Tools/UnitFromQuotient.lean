import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Detecting the unit by a bounded monomial quotient

A successful regular normalization gives the first paired exponent:
positivity of the quotient excludes earlier terms, and its nonzero
limiting value excludes a strictly later first exponent.
Source: `05-elimination.tex:687–705,725–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

open private PacketFormula.order_of_monomial_on from Hilbert16.CleanRoom.Shift

/-- The coefficient at the sum of two lower exponent bounds uses
only the two coefficients at those bounds. -/
theorem lower_product_coefficients {m : ℕ} {R : Type} [CommRing R]
    (a b : HahnSeries (Retest.FlagExponent m) R) (ν η : Retest.FlagExponent m)
    (left : ∀ μ, μ < ν → a.coeff μ = 0)
    (right : ∀ μ, μ < η → b.coeff μ = 0) :
    (∀ μ, μ < ν + η → (a * b).coeff μ = 0) ∧
    (a * b).coeff (ν + η) = a.coeff ν * b.coeff η := by
  classical
  have bound (p : Retest.FlagExponent m × Retest.FlagExponent m)
      (hp : p.1 ∈ a.support) (hq : p.2 ∈ b.support) : ν ≤ p.1 ∧ η ≤ p.2 :=
    ⟨le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hp (left _ h),
      le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hq (right _ h)⟩
  constructor
  · intro μ hμ
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
    have H := bound p hu hv
    have ge := add_le_add H.1 H.2
    rw [eq] at ge
    exact (hμ.not_ge ge).elim
  · rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (ν,η)
    · intro p hp diff
      obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
      obtain ⟨h₁,h₂⟩ := bound p hu hv
      have e : p.1 = ν := by
        apply le_antisymm _ h₁
        have h := add_le_add_left h₂ p.1
        rw [add_comm η p.1,add_comm p.2 p.1,eq] at h
        exact (add_le_add_iff_right η).mp h
      rw [e] at eq
      exact (diff (Prod.ext e (add_left_cancel eq))).elim
    · intro absent
      by_cases ha : a.coeff ν = 0
      · simp [ha]
      have hb : b.coeff η = 0 := by
        by_contra hb
        exact absent (Finset.mem_antidiagonal.mpr
          ⟨(HahnSeries.mem_support _ _).mpr ha, (HahnSeries.mem_support _ _).mpr hb, rfl⟩)
      simp [hb]

namespace Endpoint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- If the quotient by a specified monomial is bounded on a genuine
ordinary neighborhood and has a nonzero limiting value at the hits,
then the selected leading coefficient is a unit. -/
theorem unit_of_bounded_quotient (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (γ : Retest.FlagExponent X.m) (c : ℝ)
    (hc : c ≠ 0)
    (bound : PacketFormula.BoundedNear X.anchors.point X.b
      (X.history.value (.mul (.base i) (.monomial (-exponentCoordinates X.m γ)))))
    (lim : Tendsto (X.history.value (.mul (.base i) (.monomial (-exponentCoordinates X.m γ))) ∘
      X.anchors.point) atTop (𝓝 c)) : X.UnitAt i := by
  let f : PacketFormula (X.d+1) X.n X.m X.k := .mul (.base i) (.monomial (-exponentCoordinates X.m γ))
  have adm : Stage.wellFormed X.slots X.anchors f := ⟨trivial,trivial⟩
  obtain ⟨ok,res,pay⟩ := (calculus.1 X).1 f adm
  let R := (X.history.packet f).get ok
  have positive : R.Positive := res.2.2.2 bound
  obtain ⟨L⟩ := (pay positive).2
  have t : Tendsto (fun a => (R.value (X.anchors.point a) : ℂ)) atTop (𝓝 (c : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto c).comp lim).congr' ?_
    filter_upwards [PacketFormula.result_tail X.slots X.anchors res] with a ha
    exact (congrArg Complex.ofReal (res.2.2.1 ha)).symm
  have val (sign : Bool) : Germ.value ((R.core.tree.array sign).coeff 0 : Germ (𝓝 X.b) ℂ) = (c : ℂ) :=
    tendsto_nhds_unique (limit_at_anchors (P := X.field) (A := X.anchors) res.1 L sign) t
  have neValue (sign : Bool) : Germ.value ((R.core.tree.array sign).coeff 0 : Germ (𝓝 X.b) ℂ) ≠ 0 := by
    rw [val sign]
    exact Complex.ofReal_ne_zero.mpr hc
  have neCoeff (sign : Bool) : (R.core.tree.array sign).coeff 0 ≠ 0 := by
    intro h
    apply neValue sign
    rw [h]
    rfl
  have okR : f.interpret X.slots X.anchors = some R := (Option.some_get ok).symm
  let state := PacketFormula.CurrentState.initial X.slots X.anchors
  obtain ⟨out, receipt, read⟩ := Option.map_eq_some_iff.mp okR
  obtain ⟨left, right, hLeft, hRight, formula⟩ := PacketFormula.mul_read X.slots receipt
  have hLookup : left = state.lookup i := (Option.some.inj hLeft).symm
  subst left
  let Z := right.result (state.lookup i).change.next
  have formal (sign : Bool) : (R.core.tree.array sign).toHahnSeries =
      ((X.slots i).core.tree.array sign).toHahnSeries * (Z.core.tree.array sign).toHahnSeries := by
    rw [← read]
    exact formula sign
  have nz : ¬ (X.slots i).core.tree.array.IsZero := by
    intro z
    apply neCoeff true
    change (R.core.tree.array true).toHahnSeries.coeff 0 = 0
    have zero : ((X.slots i).core.tree.array true).toHahnSeries = 0 := by
      apply HahnSeries.ext
      funext μ
      exact z true μ
    rw [formal true,zero,zero_mul]
    rfl
  let ν := X.firstExponent i nz
  have first : FirstPairedExponent (X.slots i).core ν := (first_paired_exponent _ nz).choose_spec
  have prod (sign : Bool) :
      (∀ μ, μ < ν + -γ → (R.core.tree.array sign).coeff μ = 0) ∧
      (R.core.tree.array sign).coeff (ν + -γ) = ((X.slots i).core.tree.array sign).coeff ν := by
    have right := PacketFormula.order_of_monomial_on X.slots _ hRight sign
    rw [negate_order, exponentOfCoordinates_coordinates] at right
    obtain ⟨vanish, coefficient⟩ := lower_product_coefficients
      ((X.slots i).core.tree.array sign).toHahnSeries (Z.core.tree.array sign).toHahnSeries
      ν (-γ) (first.2 sign) right.1
    change (∀ μ, μ < ν + -γ → (R.core.tree.array sign).toHahnSeries.coeff μ = 0) ∧
      (R.core.tree.array sign).toHahnSeries.coeff (ν + -γ) = ((X.slots i).core.tree.array sign).toHahnSeries.coeff ν
    rw [formal sign,coefficient,show (Z.core.tree.array sign).toHahnSeries.coeff (-γ) = 1 from right.2,mul_one]
    exact ⟨vanish,rfl⟩
  have eq : ν = γ := by
    apply le_antisymm
    · by_contra! h
      exact neCoeff true ((prod true).1 0 (by rw [← sub_eq_add_neg]; exact sub_pos.mpr h))
    · by_contra! h
      obtain ⟨sign,nonzero⟩ := first.1
      apply nonzero
      rw [← (prod sign).2]
      exact positive sign _ (by rw [← sub_eq_add_neg]; exact sub_neg.mpr h)
  have f_eq : f = X.division i nz := by
    change _ = PacketFormula.mul (.base i) (.monomial (-exponentCoordinates X.m ν))
    rw [eq]
  have ok' : X.history.packet (X.division i nz) = some R := by
    rw [← f_eq]
    exact (Option.some_get ok).symm
  apply X.unit_of_first i calculus nz
  intro sign
  rw [← (X.normalized i nz ok').2.1 sign]
  exact neValue sign

#print axioms lower_product_coefficients
#print axioms unit_of_bounded_quotient

end Endpoint
end Hilbert16.CleanRoom
